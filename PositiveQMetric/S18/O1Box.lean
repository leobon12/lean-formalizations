import PositiveQMetric.S18.O1BoxDefs

/-!
# O1-Box: Lemma 13.28's box statement with the discount set and the buffers as parameters

**Target** (packet O1-Box): O1-Placed's named hypothesis `O1PlacedBoxInput`, the construction of
Lemma 13.28 (Prop. 13.19 with strict reserves, Lemmas 13.21–13.27) on the event "a protected mark in
every prescribed box", stated with the discount set and the buffers as parameters of an explicit
convention, in a form that instantiates to C7's contract, with the instance for the repaired
convention.

**Statement** (`o1box_placedBoxInput_holds`). For any geometric template contract `Geom`, inner body
`Inner` (unit coordinates) and placement `place`, the box statement `O1BoxInputG` holds for the
convention contract `O1BoxOKConv Geom Inner` — templates paired with their discount set `Disc`,
`Geom` on the template, the profile's positive part inside `Disc` and every buffer off `Disc`
(`O1BoxConv`), `Disc ⊆ Inner` — CONDITIONAL on the ONE named hypothesis `O1BoxCertInput` (the same
statement with "a Definition 13.24 certificate for the placed datum exists" in place of "the placed
datum's working event holds"; outer measure, so no event is defined through a certificate).

**Instances.**
* C5 (`o1box_placedBoxInput_C5`, `o1box_T18F4O1GR`): `O1PlacedBoxInput` itself, hence field 4's O1
  gate `T18F4O1GR` through O1-Placed's chain;
* C7 strict (`O1PlacedBoxInputC7`, QAUDIT-9 §K5 item 1) and C7 with the repaired convention
  (`O1PlacedBoxInputC7r`), with every placed template satisfying `T18C7Ctr`, resp. `T18C7CtrR`
  (`o1box_C7_ctr`, `o1box_C7r_ctr`); the strict form implies the repaired one (`o1box_C7_toR`).

**What the convention means at the certificate** (`o1box_cert_noDiscount`): every certificate for a
datum satisfying the convention carries no discount on its buffers, leaf stubs, leaf holes and outer
holes, and its positive profile lies in `Lin ∩ Disc` (discount only inside the inner body).

**Finding F1** (`o1box_zeroHoles_unweightedWall`, `o1box_c7hbuff_unweightedWall`,
`o1box_C7_cert_unweightedWall`): holes at weight EXACTLY 1 force unweighted walls. If the profile
vanishes on the outer wall's holes (as C7's `hbuff`, `Disjoint buffers (tsupport f)`, forces through
`outer_holes ⊆ ⋃ leafHole ⊆ leafOuter ⊆ buffers`), and the wall slab is preconnected and meets both
holes and non-holes, then `Bminus ≤ 1`, so (13.18) becomes `2A < aWall`: the wall must be thick in
unweighted cost; the paper's thin walls of weight `B > 1` (Lemmas 13.21–13.22) are excluded. The
repaired convention (`f ≤ 0` on the buffers: weight `≥ 1`, no discount) allows them.

**Probes**: the hypothesis is consistent (`o1box_certInput_of_one_le`: it holds at `η ≥ 1` for every
contract with one template; the contracts are inhabited, `o1box_C5r_inhabited`,
`o1box_C7_inhabited`); the conclusion has content (`o1box_marginal`: the marginal restoration bound at
`2η`, instantiated for C7 in `o1box_C7r_marginal`); the convention admits genuine discounts
(`o1box_C7_discount_inhabited`: a C7 template with positive profile and C7's strict buffer clause), so
it does not force the zero profile, for which the active interval is impossible
(`o1real_not_active_of_nonpos`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The named hypothesis -/

/-- **The named hypothesis: the construction of Lemma 13.28 produces Definition 13.24 certificates on
the marks event.** There are a strict reserve `ρ' ∈ (0, 1)`, for every shift `σ` a finite family `T σ`
of templates satisfying `Ok`, a threshold `σR`, and finitely many boxes (centres `u i`, radius
`θb > 0`, label units), such that for `σ ≥ σR`, every capped good level `j` and every centre `z`: a
protected mark in every box (`o1pMarks`, D1-R4's relaxed witness at reserve `ρ'`) without a
certificate (`O1RealCertAt`, recentred at the label) for any placed template of `T σ` has outer
probability `≤ η`. This is what Prop. 13.19 with strict reserves (per realization, from the trimmed
marks, SV-18.9), Lemmas 13.21–13.26 (walls, gates, ports, certificate) and Lemma 13.27 (finitely many
templates, uniformly in the level) deliver. -/
def O1BoxCertInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ η : ℝ) {Tm : Type*}
    (Ok : Tm → Prop) (place : Tm → Space p.d → ℝ → T18PDc3bArmData p.d) (v : ℤ → Space p.d) :
    Prop :=
  ∃ (ρ' : ℝ) (T : ℤ → ℕ → Tm) (σR : ℤ) (m : ℕ) (u : Fin m → Space p.d) (θb : ℝ),
    0 < ρ' ∧ ρ' < 1 ∧ (∀ σ, (range (T σ)).Finite) ∧ (∀ σ k, Ok (T σ k)) ∧ 0 < θb ∧
    ∀ σ : ℤ, σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p (o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j ∩
        {h | ¬ ∃ k, O1RealCertAt D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
          (place (T σ k) (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h}) ≤ ENNReal.ofReal η

/-- **The convention contract**: a template paired with its discount set `Disc`; the geometric
contract `Geom` on the template, the convention `O1BoxConv` (positive profile inside `Disc`, every
buffer off `Disc`), and `Disc` inside the inner body `Inner`. -/
def O1BoxOKConv {d : ℕ} (Geom : T18O1Template d → Prop) (Inner : Set (Space d))
    (τD : T18O1Template d × Set (Space d)) : Prop :=
  Geom τD.1 ∧ O1BoxConv τD.2 τD.1.f τD.1.buffers ∧ τD.2 ⊆ Inner

/-! ## §2. The main theorem -/

/-- **Certificates give the box statement, for any contract and placement** (Lemma 13.25 at every
placed label, `o1real_badSet_le_cert`). -/
theorem o1box_inputG_of_cert (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ η : ℝ)
    {Tm : Type*} (Ok : Tm → Prop) (place : Tm → Space p.d → ℝ → T18PDc3bArmData p.d)
    (v : ℤ → Space p.d) (H : O1BoxCertInput p D E c ARev pRev b₂ η Ok place v) :
    O1BoxInputG p D E c ARev pRev b₂ η Ok place v := by
  obtain ⟨ρ', T, σR, m, u, θb, h0, h1, hfin, hT, hθ, hR⟩ := H
  exact ⟨ρ', T, σR, m, u, θb, h0, h1, hfin, hT, hθ, fun σ hσ j hj z =>
    (o1real_badSet_le_cert D E _ _ _ _).trans (hR σ hσ j hj z)⟩

/-- **O1-Box's target: Lemma 13.28's box statement with the discount set and the buffers as
parameters**, CONDITIONAL on the named hypothesis `O1BoxCertInput`. For every geometric contract
`Geom`, inner body `Inner` and placement `place`: templates `τ` paired with a discount set `Disc`
satisfying the convention (`O1BoxConv Disc τ.f τ.buffers`: discount support inside `Disc`, stubs,
holes and buffers off it — `o1box_cert_noDiscount`) and `Disc ⊆ Inner`, a finite family of them
restores on the marks event up to probability `η`. Instances: C5 (`o1box_placedBoxInput_C5`, which is
`O1PlacedBoxInput`), C7 (`o1box_placedBoxInputC7_holds`) and C7 with the repaired convention
(`o1box_placedBoxInputC7r_holds`). -/
theorem o1box_placedBoxInput_holds (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (ARev pRev b₂ η : ℝ) (Geom : T18O1Template p.d → Prop) (Inner : Set (Space p.d))
    (place : T18O1Template p.d → Space p.d → ℝ → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (H : O1BoxCertInput p D E c ARev pRev b₂ η (O1BoxOKConv Geom Inner)
      (fun τD => place τD.1) v) :
    O1BoxInputG p D E c ARev pRev b₂ η (O1BoxOKConv Geom Inner) (fun τD => place τD.1) v :=
  o1box_inputG_of_cert p D E c ARev pRev b₂ η _ _ v H

/-! ## §3. The C5 instance: `O1PlacedBoxInput` and field 4's O1 gate -/

/-- **C5 instance: `O1PlacedBoxInput`**, CONDITIONAL on the named hypothesis for C5's geometric
contract (`T18O1TemplateOK`, smoothness) with any inner body. -/
theorem o1box_placedBoxInput_C5 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (c₁ ARev pRev b₂ η : ℝ) (P : O1RealPre) (g : ℝ) (K : T18O1C5Consts) (θa r₀ : ℝ)
    (v : ℤ → Space p.d) (Inner : Set (Space p.d)) (hK : O1RealAgreeL K P g) (hθa : 0 < θa)
    (hlo : P.a_f + θa < r₀) (hhi : r₀ + θa < P.b_f)
    (hv : ∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J)
    (H : O1BoxCertInput p D E c ARev pRev b₂ η
      (O1BoxOKConv (fun τ => T18O1TemplateOK K τ ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑τ.f) Inner)
      (fun τD => t18o1Place p.ξ.1 c c₁ K τD.1) v) :
    O1PlacedBoxInput p D E c c₁ ARev pRev b₂ η P g :=
  o1box_C5_placedBoxInput p D E c c₁ ARev pRev b₂ η P g K θa r₀ v hK hθa hlo hhi hv
    ((o1box_placedBoxInput_holds p D E c ARev pRev b₂ η _ Inner _ v H).mono
      fun _ h => ⟨h.1.1, h.1.2, h.2.1⟩)

/-- **The named hypothesis for every input of `O1PlacedBoxInputAll`** (C5 contract, inner body
`univ`; the static data `K, θa, r₀, v` as in `O1PlacedBoxInput`). -/
def O1BoxCertInputAll5 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ →
    ∀ (P : O1RealPre), Real.sqrt p.d * P.b_f < 1 → ∀ (g : ℝ), 0 < g → ∀ η : ℝ, 0 < η →
      ∃ (K : T18O1C5Consts) (θa r₀ : ℝ) (v : ℤ → Space p.d),
        O1RealAgreeL K P g ∧ 0 < θa ∧ P.a_f + θa < r₀ ∧ r₀ + θa < P.b_f ∧
        (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
        O1BoxCertInput p D E c ARev pRev b₂ η
          (O1BoxOKConv (fun τ => T18O1TemplateOK K τ ∧
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑τ.f) univ)
          (fun τD => t18o1Place p.ξ.1 c c₁ K τD.1) v

theorem o1box_placedBoxInputAll (p : Parameters) (H : O1BoxCertInputAll5 p) :
    O1PlacedBoxInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ P hP g hg η hη
  obtain ⟨K, θa, r₀, v, hK, hθa, hlo, hhi, hv, HC⟩ :=
    H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ P hP g hg η hη
  exact o1box_placedBoxInput_C5 p D E c c₁ ARev pRev b₂ η P g K θa r₀ v univ hK hθa hlo hhi hv HC

/-- **Field 4's O1 gate (Lemma 13.28 with the arm constants fixed first), CONDITIONAL on the named
hypothesis** (O1-Placed's chain `o1placed_T18F4O1GR`). -/
theorem o1box_T18F4O1GR (p : Parameters) (H : O1BoxCertInputAll5 p) : T18F4O1GR p :=
  o1placed_T18F4O1GR p (o1box_placedBoxInputAll p H)

/-! ## §4. The C7 instances -/

/-- Agreement of C7 label constants with constants fixed before Lemma 13.28 (all but Prop. 13.19's
outputs `b'`, `rG`; C7's `T18GPreAgree`). -/
def O1BoxAgreeC7 (K K₀ : T18C7Consts) : Prop :=
  K.a_f = K₀.a_f ∧ K.b_f = K₀.b_f ∧ K.ρc = K₀.ρc ∧ K.Hm = K₀.Hm ∧ K.αm = K₀.αm ∧
    K.βm = K₀.βm ∧ K.ℓm = K₀.ℓm ∧ K.ℓp = K₀.ℓp ∧ K.a' = K₀.a' ∧ K.A' = K₀.A' ∧ K.rI = K₀.rI ∧
    K.Λ' = K₀.Λ' ∧ K.wm = K₀.wm

/-- The C7 template contract with smoothness (strict buffer clause). -/
def O1BoxOKC7 {d : ℕ} (K : T18C7Consts) (τ : T18O1Template d) : Prop :=
  T18O1TemplateOKC7 K τ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑τ.f

/-- The C7 template contract with smoothness, repaired convention (a template paired with its
discount set inside C7's support annulus `{1 < ρ < ρc}`). -/
def O1BoxOKC7r {d : ℕ} (K : T18C7Consts) : T18O1Template d × Set (Space d) → Prop :=
  O1BoxOKConv (fun τ => O1BoxGeomC7 K τ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑τ.f)
    {w | 1 < cubicalRadius w ∧ cubicalRadius w < K.ρc}

/-- **`O1PlacedBoxInputC7`** (QAUDIT-9 §K5 item 1): `O1PlacedBoxInput` with C7's constants, the C7
unit contract `T18O1TemplateOKC7` and the placement with C7's eligible set. -/
def O1PlacedBoxInputC7 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    (K₀ : T18C7Consts) : Prop :=
  ∃ (K : T18C7Consts) (θa r₀ : ℝ) (v : ℤ → Space p.d),
    O1BoxAgreeC7 K K₀ ∧ 0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
    (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
    O1BoxInputG p D E c ARev pRev b₂ η (O1BoxOKC7 K) (o1boxPlaceC7 p.ξ.1 c c₁ K) v

/-- **`O1PlacedBoxInputC7` with the repaired convention**: the discount set is a parameter of each
template (inside the support annulus), the buffers avoid it. -/
def O1PlacedBoxInputC7r (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    (K₀ : T18C7Consts) : Prop :=
  ∃ (K : T18C7Consts) (θa r₀ : ℝ) (v : ℤ → Space p.d),
    O1BoxAgreeC7 K K₀ ∧ 0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
    (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
    O1BoxInputG p D E c ARev pRev b₂ η (O1BoxOKC7r K) (fun τD => o1boxPlaceC7 p.ξ.1 c c₁ K τD.1) v

/-- The strict C7 statement implies the repaired one (`Disc := tsupport f`). -/
theorem o1box_C7_toR {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (H : O1PlacedBoxInputC7 p D E c c₁ ARev pRev b₂ η K₀) :
    O1PlacedBoxInputC7r p D E c c₁ ARev pRev b₂ η K₀ := by
  obtain ⟨K, θa, r₀, v, hK, hθ, hlo, hhi, hv, HG⟩ := H
  exact ⟨K, θa, r₀, v, hK, hθ, hlo, hhi, hv,
    HG.map (fun τ => (τ, tsupport τ.f))
      (fun _ h => ⟨⟨h.1.1, h.2⟩, o1boxConv_of_disjoint_tsupport h.1.2, h.1.1.hann⟩) fun _ => rfl⟩

/-- The named hypothesis at C7 (strict buffer clause). -/
def O1BoxCertInputC7 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    (K₀ : T18C7Consts) : Prop :=
  ∃ (K : T18C7Consts) (θa r₀ : ℝ) (v : ℤ → Space p.d),
    O1BoxAgreeC7 K K₀ ∧ 0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
    (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
    O1BoxCertInput p D E c ARev pRev b₂ η (O1BoxOKC7 K) (o1boxPlaceC7 p.ξ.1 c c₁ K) v

/-- The named hypothesis at C7 with the repaired convention. -/
def O1BoxCertInputC7r (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    (K₀ : T18C7Consts) : Prop :=
  ∃ (K : T18C7Consts) (θa r₀ : ℝ) (v : ℤ → Space p.d),
    O1BoxAgreeC7 K K₀ ∧ 0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
    (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
    O1BoxCertInput p D E c ARev pRev b₂ η (O1BoxOKC7r K)
      (fun τD => o1boxPlaceC7 p.ξ.1 c c₁ K τD.1) v

/-- **C7 instance**, CONDITIONAL on the named hypothesis at C7. -/
theorem o1box_placedBoxInputC7_holds (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (c₁ ARev pRev b₂ η : ℝ) (K₀ : T18C7Consts)
    (H : O1BoxCertInputC7 p D E c c₁ ARev pRev b₂ η K₀) :
    O1PlacedBoxInputC7 p D E c c₁ ARev pRev b₂ η K₀ := by
  obtain ⟨K, θa, r₀, v, hK, hθ, hlo, hhi, hv, HC⟩ := H
  exact ⟨K, θa, r₀, v, hK, hθ, hlo, hhi, hv, o1box_inputG_of_cert p D E c ARev pRev b₂ η _ _ v HC⟩

/-- **C7 instance with the repaired convention** (the main theorem `o1box_placedBoxInput_holds` at
`Geom := O1BoxGeomC7 K ∧ smooth`, `Inner := {1 < ρ < ρc}`), CONDITIONAL on the named hypothesis at
C7r. -/
theorem o1box_placedBoxInputC7r_holds (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (c₁ ARev pRev b₂ η : ℝ) (K₀ : T18C7Consts)
    (H : O1BoxCertInputC7r p D E c c₁ ARev pRev b₂ η K₀) :
    O1PlacedBoxInputC7r p D E c c₁ ARev pRev b₂ η K₀ := by
  obtain ⟨K, θa, r₀, v, hK, hθ, hlo, hhi, hv, HC⟩ := H
  exact ⟨K, θa, r₀, v, hK, hθ, hlo, hhi, hv,
    o1box_placedBoxInput_holds p D E c ARev pRev b₂ η _ _ (o1boxPlaceC7 p.ξ.1 c c₁ K) v HC⟩

/-- **Every placed template of the C7 statement satisfies C7's contract `T18C7Ctr`** (the statement
instantiates to C7's contract). -/
theorem o1box_C7_ctr {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18C7Consts)
    {τ : T18O1Template d} (hτ : O1BoxOKC7 K τ) (z : Space d) {r : ℝ} (hr : 0 < r) :
    T18C7Ctr ξ c K (o1boxPlaceC7 ξ c c₁ K τ z r) z r (o1boxPlaceC7 ξ c c₁ K τ z r).base.f
      (o1boxPlaceC7 ξ c c₁ K τ z r).base.U c₁ :=
  o1box_placeC7_ctr ξ c c₁ K τ hτ.1 z hr

/-- **Every placed template of the repaired C7 statement satisfies the repaired contract
`T18C7CtrR`**, with the convention for the placed discount set inside the placed annulus. -/
theorem o1box_C7r_ctr {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18C7Consts)
    {τD : T18O1Template d × Set (Space d)} (hτ : O1BoxOKC7r K τD) (z : Space d) {r : ℝ}
    (hr : 0 < r) :
    T18C7CtrR ξ c K (o1boxPlaceC7 ξ c c₁ K τD.1 z r) z r (o1boxPlaceC7 ξ c c₁ K τD.1 z r).base.f
        (o1boxPlaceC7 ξ c c₁ K τD.1 z r).base.U c₁ ∧
      O1BoxConv (t18o1Pt z r '' τD.2) (o1boxPlaceC7 ξ c c₁ K τD.1 z r).base.f
        (o1boxPlaceC7 ξ c c₁ K τD.1 z r).base.buffers ∧
      t18o1Pt z r '' τD.2 ⊆
        {w | r < cubicalRadius (w - z) ∧ cubicalRadius (w - z) < K.ρc * r} :=
  o1box_placeC7r_ctr' ξ c c₁ K τD.2 τD.1 ⟨hτ.1.1, hτ.2.1, hτ.2.2⟩ z hr

/-! ## §5. The convention at the certificate -/

/-- **Under the convention a certificate carries no discount on its buffers, leaf stubs and holes**:
for a certificate of a datum whose profile and buffers satisfy `O1BoxConv Disc`, the profile is
`≤ 0` (weight `e^{−ξ f} ≥ 1` for `ξ ≥ 0`) on every buffer, leaf stub `leafOuter i`, leaf hole and
outer-wall hole, and its positive part lies in `Lin ∩ Disc` (discount only inside the inner body). -/
theorem o1box_cert_noDiscount {p : Parameters} {D E : Rule p} {r : ℝ} {z : Space p.d}
    {θ : T18PDc3bArmData p.d} {h : Distribution p.d} {Disc : Set (Space p.d)}
    (hc : O1RealCertAt D E r z θ h) (hconv : O1BoxConv Disc θ.base.f θ.base.buffers) :
    ∃ cert : S17.WallCertificate (Space p.d),
      cert.profile = θ.base.f ∧ cert.buffers = θ.base.buffers ∧
      (∀ k, ∀ x ∈ cert.buffers k, cert.profile x ≤ 0) ∧
      (∀ i, ∀ x ∈ cert.leafOuter i, cert.profile x ≤ 0) ∧
      (∀ i, ∀ x ∈ cert.leafHole i, cert.profile x ≤ 0) ∧
      (∀ x ∈ cert.outerWall.holes, cert.profile x ≤ 0) ∧
      (∀ x, 0 < cert.profile x → x ∈ cert.Lin ∩ Disc) := by
  obtain ⟨cert, eX, -, hf, -, -, -, -, -, -, -, hbuf, -⟩ := hc
  have hb : ∀ k, ∀ x ∈ cert.buffers k, cert.profile x ≤ 0 := by
    intro k x hx
    rw [hf]; rw [hbuf] at hx
    exact hconv.nonpos k x hx
  have hs : ∀ i, ∀ x ∈ cert.leafOuter i, cert.profile x ≤ 0 := fun i x hx =>
    hb _ x (cert.leafOuter_buffer i hx)
  have hh : ∀ i, ∀ x ∈ cert.leafHole i, cert.profile x ≤ 0 := fun i x hx =>
    hs i x (cert.leafHole_sub i hx)
  refine ⟨cert, hf, hbuf, hb, hs, hh, fun x hx => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (cert.outer_holes hx)
    exact hh i x hi
  · rcases cert.carrier_sub (cert.carrier_pos x hx) with hL | hH
    · exact hL
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hH
      exact absurd (hh i x hi) (not_le.mpr hx)
  · rw [hf] at hx
    exact hconv.pos x hx

/-- Nonpositive profile means weight at least `1` (for `ξ ≥ 0`). -/
theorem o1box_weight_ge_one {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    (hξ : 0 ≤ cert.ξ) {x : X} (hx : cert.profile x ≤ 0) : 1 ≤ cert.weight x := by
  show 1 ≤ Real.exp (-cert.ξ * cert.profile x)
  exact Real.one_le_exp (by nlinarith)

/-! ## §6. Finding F1: holes at weight exactly 1 force unweighted walls -/

/-- The outer wall's slab `{x ∈ constraint | low ≤ coordinate x ≤ high}`. -/
def o1boxSlab {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X) : Set X :=
  {x | x ∈ cert.outerWall.constraint ∧ cert.outerWall.low ≤ cert.outerWall.coordinate x ∧
    cert.outerWall.coordinate x ≤ cert.outerWall.high}

/-- **F1, generic form: a profile vanishing on the outer wall's holes forces `Bminus ≤ 1`**, hence
(13.18) reads `2A < aWall`, whenever the wall slab is preconnected and meets both the holes and their
complement. (On the slab, the holes have weight exactly `1` and the rest weight `≥ Bminus`; the
profile is continuous, so with `Bminus > 1` the slab would split into two disjoint closed pieces.) -/
theorem o1box_zeroHoles_unweightedWall {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    (hzero : ∀ x ∈ cert.outerWall.holes, cert.profile x = 0)
    (hconn : IsPreconnected (o1boxSlab cert))
    (hH : ∃ x ∈ o1boxSlab cert, x ∈ cert.outerWall.holes)
    (hN : ∃ x ∈ o1boxSlab cert, x ∉ cert.outerWall.holes) :
    cert.Bminus ≤ 1 ∧ 2 * cert.A < cert.aWall := by
  have hB : cert.Bminus ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    have hc := cert.profile_continuous
    have hu : IsClosed {x | cert.profile x = 0} := isClosed_eq hc continuous_const
    have hv : IsClosed {x | cert.Bminus ≤ Real.exp (-cert.ξ * cert.profile x)} :=
      isClosed_le continuous_const (Real.continuous_exp.comp (continuous_const.mul hc))
    have hsub : o1boxSlab cert ⊆
        {x | cert.profile x = 0} ∪ {x | cert.Bminus ≤ Real.exp (-cert.ξ * cert.profile x)} := by
      intro x hx
      by_cases hxh : x ∈ cert.outerWall.holes
      · exact Or.inl (hzero x hxh)
      · exact Or.inr (cert.wall_weight x hx.1 hxh hx.2.1 hx.2.2)
    obtain ⟨x, hxS, hxh⟩ := hH
    obtain ⟨y, hyS, hyh⟩ := hN
    obtain ⟨w, -, hw0, hwB⟩ := isPreconnected_closed_iff.mp hconn _ _ hu hv hsub
      ⟨x, hxS, hzero x hxh⟩ ⟨y, hyS, cert.wall_weight y hyS.1 hyh hyS.2.1 hyS.2.2⟩
    have hw0' : cert.profile w = 0 := hw0
    have hwB' : cert.Bminus ≤ Real.exp (-cert.ξ * cert.profile w) := hwB
    rw [hw0', mul_zero, Real.exp_zero] at hwB'
    linarith
  refine ⟨hB, ?_⟩
  have h1 := cert.reserve_wall
  have h2 := cert.aWall_pos
  nlinarith

/-- **F1 for C7's buffer clause**: a certificate whose buffers avoid the support of its profile (C7's
`hbuff`) has a profile vanishing on the outer wall's holes (`outer_holes ⊆ ⋃ leafHole ⊆ leafOuter ⊆
buffers`), hence unweighted walls. -/
theorem o1box_c7hbuff_unweightedWall {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    (hbuf : ∀ k, Disjoint (cert.buffers k) (tsupport cert.profile))
    (hconn : IsPreconnected (o1boxSlab cert))
    (hH : ∃ x ∈ o1boxSlab cert, x ∈ cert.outerWall.holes)
    (hN : ∃ x ∈ o1boxSlab cert, x ∉ cert.outerWall.holes) :
    cert.Bminus ≤ 1 ∧ 2 * cert.A < cert.aWall := by
  refine o1box_zeroHoles_unweightedWall cert (fun x hx => ?_) hconn hH hN
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cert.outer_holes hx)
  have hxb : x ∈ cert.buffers (cert.leafIndex i) :=
    cert.leafOuter_buffer i (cert.leafHole_sub i hi)
  exact image_eq_zero_of_notMem_tsupport (disjoint_left.mp (hbuf _) hxb)

/-- **F1 at a placed C7 datum**: every certificate for a datum satisfying C7's contract `T18C7Ctr` (so
every certificate the named hypothesis at C7 can supply) has unweighted walls as soon as its outer
slab is preconnected and meets both holes and non-holes. -/
theorem o1box_C7_cert_unweightedWall {p : Parameters} {D E : Rule p} {r : ℝ} {z : Space p.d}
    {θ : T18PDc3bArmData p.d} {h : Distribution p.d} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C7Consts}
    {fL : Space p.d → ℝ} {UL : Set (Space p.d)} {c₁ : ℝ}
    (hctr : T18C7Ctr ξ c K θ z r fL UL c₁) (hc : O1RealCertAt D E r z θ h) :
    ∃ cert : S17.WallCertificate (Space p.d), cert.profile = θ.base.f ∧
      cert.buffers = θ.base.buffers ∧
      (IsPreconnected (o1boxSlab cert) → (∃ x ∈ o1boxSlab cert, x ∈ cert.outerWall.holes) →
        (∃ x ∈ o1boxSlab cert, x ∉ cert.outerWall.holes) →
          cert.Bminus ≤ 1 ∧ 2 * cert.A < cert.aWall) := by
  obtain ⟨cert, eX, -, hf, -, -, -, -, -, -, -, hbuf, -⟩ := hc
  refine ⟨cert, hf, hbuf, fun hconn hH hN => o1box_c7hbuff_unweightedWall cert (fun k => ?_) hconn
    hH hN⟩
  rw [hbuf, hf, hctr.hf]
  exact hctr.hbuff k

/-! ## §7. Probes -/

/-- **Probe 1 (the named hypothesis is consistent).** For every contract with one template, the named
hypothesis holds at every `η ≥ 1` (boxes: none; all bounds are `≤ 1`). So the hypothesis is not
self-contradictory; its content is the bound at small `η`. -/
theorem o1box_certInput_of_one_le (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ)
    {η : ℝ} (hη : 1 ≤ η) {Tm : Type*} (Ok : Tm → Prop)
    (place : Tm → Space p.d → ℝ → T18PDc3bArmData p.d) (v : ℤ → Space p.d) {τ₀ : Tm}
    (hτ₀ : Ok τ₀) : O1BoxCertInput p D E c ARev pRev b₂ η Ok place v := by
  refine ⟨1 / 2, fun _ _ => τ₀, 0, 0, Fin.elim0, 1, by norm_num, by norm_num, fun σ => ?_,
    fun _ _ => hτ₀, one_pos, fun σ _ j _ z => ?_⟩
  · exact (finite_singleton τ₀).subset range_const_subset
  · calc _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hη

/-- **Probe 2a (the C5 convention contract is inhabited)**, by the zero template with an empty
discount set. -/
theorem o1box_C5r_inhabited (d : ℕ) (K : T18O1C5Consts) (Inner : Set (Space d)) :
    O1BoxOKConv (fun τ => T18O1TemplateOK K τ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑τ.f) Inner
      (o1deepTemplate d K, ∅) := by
  refine ⟨⟨o1deep_templateOK d K, ?_⟩, ⟨fun x hx => ?_, fun _ => disjoint_empty _⟩, empty_subset _⟩
  · show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : Space d => (0 : ℝ))
    exact contDiff_const
  · exact absurd hx (lt_irrefl 0)

/-- The zero C7 template: profile `0`, all working regions the open band, `W` the band below the
collector, the collar `{ρc ≤ ρ ≤ 2ρc}`, the two collar spheres, `other` beyond `wm`. -/
def o1boxZeroC7 (d : ℕ) (K : T18C7Consts) : T18O1Template d :=
  ⟨0, {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f},
    {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.ρc},
    {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f},
    {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f},
    {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f},
    fun _ => {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f},
    fun _ _ => {w | K.wm < cubicalRadius w},
    {w | K.ρc ≤ cubicalRadius w ∧ cubicalRadius w ≤ 2 * K.ρc},
    {w | cubicalRadius w = K.ρc}, {w | cubicalRadius w = 2 * K.ρc}⟩

/-- **The C7 geometric clauses hold for any profile supported in `W ∩ {1 < ρ < ρc}`** on the regions
of the zero C7 template. -/
theorem o1box_geomC7_of_regions {d : ℕ} (K : T18C7Consts) (f : C(Space d, ℝ))
    (hf : tsupport f ⊆ {w | 1 < cubicalRadius w ∧ cubicalRadius w < K.ρc} ∩
      {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.ρc})
    (buf : ℕ → Set (Space d)) (hbo : ∀ k, IsOpen (buf k))
    (hbB : ∀ k, buf k ⊆ {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f}) :
    O1BoxGeomC7 K { o1boxZeroC7 d K with f := f, buffers := buf } := by
  have hρ := continuous_cubicalRadius (d := d)
  have hBoOpen : IsOpen {w : Space d | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f} :=
    (isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const)
  have hWOpen : IsOpen {w : Space d | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.ρc} :=
    (isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const)
  have hband := K.h_band
  have haf := K.h_af
  have hρc : K.ρc = 2 := K.ρc_eq
  have hWB : {w : Space d | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.ρc} ⊆
      {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f} := fun w hw =>
    ⟨hw.1, by linarith [hw.2]⟩
  refine
    { hB := hBoOpen, hW := hWOpen, hU := hBoOpen, hUB := subset_rfl, hBt := hBoOpen,
      hUi := hBoOpen, hbuf := hbo, hbufB := hbB, hbufBt := hbB,
      hother := fun _ _ => isOpen_lt continuous_const hρ, band := ?_, hsupp := ?_,
      hann := fun w hw => (hf hw).1, hWin := fun w hw => hw.2, hKB := ?_, hKc := ?_,
      hA0m := ?_, hA1m := ?_, hA0 := subset_rfl, hA1 := subset_rfl, hcollar := subset_rfl,
      hdisj := ?_, hWB := hWB, hotherExt := fun _ _ => subset_rfl }
  · have hcl : IsClosed {w : Space d | K.a_f ≤ cubicalRadius w ∧ cubicalRadius w ≤ K.b_f} :=
      (isClosed_le continuous_const hρ).inter (isClosed_le hρ continuous_const)
    refine closure_minimal ?_ hcl
    rintro w ((hw | hw) | hw) <;> exact ⟨hw.1.le, hw.2.le⟩
  · intro w hw
    exact ⟨(hf hw).2, hWB (hf hw).2⟩
  · intro w hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · refine (isCompact_closedBall (0 : Space d) (Real.sqrt d * (2 * K.ρc))).of_isClosed_subset
      ((isClosed_le continuous_const hρ).inter (isClosed_le hρ continuous_const)) fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_sqrt_mul_cubicalRadius w).trans
      (mul_le_mul_of_nonneg_left hw.2 (Real.sqrt_nonneg _))
  · exact (isClosed_eq hρ continuous_const).measurableSet
  · exact (isClosed_eq hρ continuous_const).measurableSet
  · refine disjoint_left.2 fun w h0 h1 => ?_
    change cubicalRadius w = K.ρc at h0
    change cubicalRadius w = 2 * K.ρc at h1
    linarith

/-- **Probe 2b (the C7 contracts are inhabited)**: the zero C7 template satisfies the strict C7
contract with smoothness, hence the repaired one with the empty discount set. -/
theorem o1box_C7_inhabited (d : ℕ) (K : T18C7Consts) :
    O1BoxOKC7 K (o1boxZeroC7 d K) ∧ O1BoxOKC7r K (o1boxZeroC7 d K, ∅) := by
  have hts : tsupport (⇑(0 : C(Space d, ℝ))) = ∅ := by
    rw [ContinuousMap.coe_zero, tsupport_zero]
  have hg : O1BoxGeomC7 K (o1boxZeroC7 d K) := by
    have := o1box_geomC7_of_regions K (0 : C(Space d, ℝ)) (by rw [hts]; exact empty_subset _)
      (fun _ => {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f})
      (fun _ => (isOpen_lt continuous_const continuous_cubicalRadius).inter
        (isOpen_lt continuous_cubicalRadius continuous_const)) (fun _ => subset_rfl)
    exact this
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑(o1boxZeroC7 d K).f := by
    show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑(0 : C(Space d, ℝ))
    rw [ContinuousMap.coe_zero]; exact contDiff_const
  refine ⟨⟨⟨hg, fun k => ?_⟩, hsm⟩, ⟨hg, hsm⟩, ⟨fun x hx => ?_, fun _ => disjoint_empty _⟩,
    empty_subset _⟩
  · show Disjoint _ (tsupport ⇑(0 : C(Space d, ℝ)))
    rw [hts]; exact disjoint_empty _
  · exact absurd hx (lt_irrefl 0)

/-- The tent profile `max(0, 1/4 − |ρ − 3/2|)`, supported in `{5/4 ≤ ρ ≤ 7/4}`. -/
def o1boxTent (d : ℕ) : C(Space d, ℝ) :=
  ⟨fun w => max 0 (1 / 4 - |cubicalRadius w - 3 / 2|), by
    have := continuous_cubicalRadius (d := d)
    fun_prop⟩

theorem o1box_tsupport_tent (d : ℕ) :
    tsupport ⇑(o1boxTent d) ⊆ {w | 5 / 4 ≤ cubicalRadius w ∧ cubicalRadius w ≤ 7 / 4} := by
  have hρ := continuous_cubicalRadius (d := d)
  refine closure_minimal (fun w hw => ?_)
    ((isClosed_le continuous_const hρ).inter (isClosed_le hρ continuous_const))
  have hw' : max 0 (1 / 4 - |cubicalRadius w - 3 / 2|) ≠ 0 := hw
  have hpos : 0 < 1 / 4 - |cubicalRadius w - 3 / 2| := by
    by_contra hle
    rw [not_lt] at hle
    exact hw' (max_eq_left hle)
  have := abs_lt.mp (by linarith : |cubicalRadius w - 3 / 2| < 1 / 4)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- **Probe 3 (the convention admits genuine discounts)**: a C7 template with a positive profile
(the tent, value `1/4` on the sphere `ρ = 3/2`) satisfies C7's geometric clauses and C7's STRICT
buffer clause (buffers `{a_f < ρ < 1}`), hence the repaired convention with `Disc = tsupport f`. So
neither form forces the zero profile, under which no active interval exists
(`o1real_not_active_of_nonpos`). -/
theorem o1box_C7_discount_inhabited (p : Parameters) (K : T18C7Consts) :
    ∃ τ : T18O1Template p.d, T18O1TemplateOKC7 K τ ∧ T18O1TemplateOKC7r K (tsupport τ.f) τ ∧
      ∃ w, 0 < τ.f w := by
  have hρ := continuous_cubicalRadius (d := p.d)
  have hband := K.h_band
  have haf := K.h_af
  have hρc : K.ρc = 2 := K.ρc_eq
  set buf : ℕ → Set (Space p.d) := fun _ => {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < 1}
  have hbo : ∀ k, IsOpen (buf k) := fun _ =>
    (isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const)
  have hbB : ∀ k, buf k ⊆ {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f} :=
    fun _ w hw => ⟨hw.1, by linarith [hw.2]⟩
  have hts := o1box_tsupport_tent p.d
  have hf : tsupport ⇑(o1boxTent p.d) ⊆ {w | 1 < cubicalRadius w ∧ cubicalRadius w < K.ρc} ∩
      {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.ρc} := fun w hw => by
    have := hts hw
    exact ⟨⟨by linarith [this.1], by linarith [this.2]⟩, ⟨by linarith [this.1], by linarith [this.2]⟩⟩
  have hg := o1box_geomC7_of_regions K (o1boxTent p.d) hf buf hbo hbB
  have hdis : ∀ k, Disjoint (buf k) (tsupport ⇑(o1boxTent p.d)) := fun k =>
    disjoint_left.mpr fun w hw hw' => by
      have := hts hw'
      have : cubicalRadius w < 1 := hw.2
      linarith [(hts hw').1]
  set τ : T18O1Template p.d := { o1boxZeroC7 p.d K with f := o1boxTent p.d, buffers := buf }
  have hτ : T18O1TemplateOKC7 K τ := ⟨hg, hdis⟩
  obtain ⟨e, he⟩ := S15.exists_cubicalRadius_eq_one p
  refine ⟨τ, hτ, hτ.toR, (3 / 2 : ℝ) • e, ?_⟩
  show 0 < max 0 (1 / 4 - |cubicalRadius ((3 / 2 : ℝ) • e) - 3 / 2|)
  rw [t18o1_cr_smul, he]
  norm_num

/-- **Probe 4 (the conclusion has content: the marginal restoration bound).** For any placement whose
placed data are admissible, the box statement at `η` gives, for its own templates and all large
shifts, `P(no placed template's working event) ≤ 2η` at every capped good level and centre (the marks
have probability `≥ 1 − η`, `o1p_marginal_of_boxRestore`). So the box statement — and the named
hypothesis — fails when the placed templates fail with probability `> 2η`; it cannot be met through a
rare marks event. -/
theorem o1box_marginal (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ)
    (ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1) (b₂ : ℝ) {η : ℝ} (hη : 0 < η)
    {Tm : Type*} {Ok : Tm → Prop} {place : Tm → Space p.d → ℝ → T18PDc3bArmData p.d}
    {v : ℤ → Space p.d}
    (hadm : ∀ τ, Ok τ → ∀ z r, 0 < r →
      (place τ z r).base.Admissible ∧ T18D1R4ArmAdm (place τ z r))
    (H : O1BoxInputG p D E c ARev pRev b₂ η Ok place v) :
    ∃ (T : ℤ → ℕ → Tm) (σ₀ : ℤ), (∀ σ k, Ok (T σ k)) ∧
      ∀ σ : ℤ, σ₀ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
          (place (T σ k) (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))} ≤ ENNReal.ofReal (2 * η) := by
  obtain ⟨ρ', T, σR, m, u, θb, hρ0, hρ1, -, hT, hθb, hR⟩ := H
  have hBB := t18pdbc_boundedBalls p hQ
  have hr : ∀ J : ℤ, 0 < (64 : ℝ) ^ J := fun J => zpow_pos (by norm_num) J
  have hW : ∀ σ z J, NullMeasurableSet {h | t18pdc3bWork p D E
      (fun z' J' k => place (T σ k) z' ((64 : ℝ) ^ J')) h (z + v J) J} (i11Law p) := by
    intro σ z J
    obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre (hBB D hD)
    obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre (hBB E hE)
    exact t18d1r4_nullMeasurable_work p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
      (hGD.and hGE) (fun h hh => hvD h hh.1) (fun h hh => hvE h hh.2)
      (fun z' J' k => place (T σ k) z' ((64 : ℝ) ^ J'))
      (fun z' J' k => (hadm _ (hT σ k) z' _ (hr J')).1)
      (fun z' J' k => (hadm _ (hT σ k) z' _ (hr J')).2) (z + v J) J
  obtain ⟨σ₀, hσ₀⟩ := o1p_marginal_of_boxRestore p hD hE hDpre hEpre (hBB D hD) (hBB E hE) c
    hp0 hp1 hρ0 hρ1 b₂
    (fun σ h z J => t18pdc3bWork p D E (fun z' J' k => place (T σ k) z' ((64 : ℝ) ^ J')) h
      (z + v J) J)
    hW (o1placedCen v u) hθb hη σR hR
  exact ⟨T, σ₀, hT, fun σ hσ j hj z => hσ₀ σ hσ j hj z⟩

/-- **Probe 4 at C7 (repaired convention, hence also strict)**: the placed C7 data are admissible
(`o1box_placeC7r_ctr`), so the repaired C7 statement gives the marginal restoration bound. -/
theorem o1box_C7r_marginal (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ)
    (c₁ ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1) (b₂ : ℝ) {η : ℝ} (hη : 0 < η)
    (K₀ : T18C7Consts) (H : O1PlacedBoxInputC7r p D E c c₁ ARev pRev b₂ η K₀) :
    ∃ (K : T18C7Consts) (v : ℤ → Space p.d) (T : ℤ → ℕ → T18O1Template p.d × Set (Space p.d))
      (σ₀ : ℤ), O1BoxAgreeC7 K K₀ ∧ (∀ σ k, O1BoxOKC7r K (T σ k)) ∧
      ∀ σ : ℤ, σ₀ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
          (o1boxPlaceC7 p.ξ.1 c c₁ K (T σ k).1 (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))} ≤
          ENNReal.ofReal (2 * η) := by
  obtain ⟨K, -, -, v, hK, -, -, -, -, HG⟩ := H
  obtain ⟨T, σ₀, hT, hB⟩ := o1box_marginal p hQ hD hDpre hE hEpre c ARev pRev hp0 hp1 b₂ hη
    (fun τD hτ z r hr => ⟨(o1box_C7r_ctr p.ξ.1 c c₁ K hτ z hr).1.adm,
      (o1box_C7r_ctr p.ξ.1 c c₁ K hτ z hr).1.armAdm⟩) HG
  exact ⟨K, v, T, σ₀, hK, hT, hB⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1box_inputG_of_cert
#print axioms PositiveQMetric.o1box_placedBoxInput_holds
#print axioms PositiveQMetric.o1box_placedBoxInput_C5
#print axioms PositiveQMetric.o1box_placedBoxInputAll
#print axioms PositiveQMetric.o1box_T18F4O1GR
#print axioms PositiveQMetric.o1box_C7_toR
#print axioms PositiveQMetric.o1box_placedBoxInputC7_holds
#print axioms PositiveQMetric.o1box_placedBoxInputC7r_holds
#print axioms PositiveQMetric.o1box_C7_ctr
#print axioms PositiveQMetric.o1box_C7r_ctr
#print axioms PositiveQMetric.o1box_cert_noDiscount
#print axioms PositiveQMetric.o1box_weight_ge_one
#print axioms PositiveQMetric.o1box_zeroHoles_unweightedWall
#print axioms PositiveQMetric.o1box_c7hbuff_unweightedWall
#print axioms PositiveQMetric.o1box_C7_cert_unweightedWall
#print axioms PositiveQMetric.o1box_certInput_of_one_le
#print axioms PositiveQMetric.o1box_C5r_inhabited
#print axioms PositiveQMetric.o1box_geomC7_of_regions
#print axioms PositiveQMetric.o1box_C7_inhabited
#print axioms PositiveQMetric.o1box_tsupport_tent
#print axioms PositiveQMetric.o1box_C7_discount_inhabited
#print axioms PositiveQMetric.o1box_marginal
#print axioms PositiveQMetric.o1box_C7r_marginal
