import PositiveQMetric.S21.T21R5R4FChain
import PositiveQMetric.S20.S20Chain
import PositiveQMetric.S21.T21R5W2Cert

/-!
# R7-F3Final (2/4): the family certificate and field 3's field inputs `T21R5cFieldInputsR4F`

Field 3's last retype of the R4/R4G field inputs (ruling Q45, T5-R4Chain's zone repair and tie,
T4d-R4's R5′):

1. **Q45, the certificate (with T3c's locality, addenda (5)–(6)).** A finite deterministic profile
   family `Fam : Fin nF → T21R5ProfileShape`, fixed before the labels (paper 5069), with a common
   outer radius `ρS` (`(Fam κ).ρ₂ = ρS`; no loss, `T21R5ProfileShape.widenOuter`,
   `t21r5r4f_family_common`). A working label carries `T21R5LabelCertF`: (a″) R5′'s lower crossing of
   the gap annulus `{ρS ≤ ‖·−z‖_∞/64^j ≤ ρX}` (quantile `aX`), (b) the thin-shell contract, and
   (c) Proposition 13.42's **construction event** `Wc g z j` (local on annuli; the bundle asks
   `T21R5W2LocalClause p 5 Wc qc`). The bundle's `T21R5ConstructionImplies` says that `Wc` gives
   **some** member `κ` with `T21R5MemberCert`, which is verbatim S20's per-profile output
   (`s20_prop1342_atLabels`, the form of `S20.finite_family_at_center_scale`, `S20/B_24.lean:547`) at
   `r = 64^j`: the insertion gain `s_j·gain` on the moved coded crossings, and the local
   chronological contract at weight `exp(−ξ f) ∘ A⁻¹` with **prescribed** inactive budget `s_j·ε₀`
   and threshold `s_j·b₀` (`t21r5r4f_memberCert_iff_works`). The old clause (a) (the member's inner
   crossing at quantile `aG`) is gone: the gain now comes from `S20.InsertionGain`.
2. **The zone at the collar gap.** The step data at `(b, κ)` are member `κ`'s profiles on
   `t21r5r4Zone p γ₁ γ₂ b` (collar gap, not the middle shell), and `9 εS ≤ 2 min(r₁−γ₁, γ₂−r₂)`:
   every label of the bin data then lies in the zone (`t21r5r4f_binData_subset_zone`), so the
   insertion clause's forced zone membership (`t21r5r4_mem_zone_of_subsetRest'`) is satisfiable.
3. **The tie** `∀ κ y, aD·C ≤ exp(−ξ·(Fam κ).prof y)·aX` (satisfiable: `t21r5r4f_exists_tie`).
4. **R5′** (T4d-R4): output events `N ∪ eventCap` (cap `D_{G−f_Z}[K](K₁,K₂) ≤ A_H·S`), charge annulus
   `(ρS, ρX)`, `ρS < ρX < 4`; the shift clause, the CM clause and the endpoint invariance are no longer
   inputs (`t21r5r4_shiftRestCap_holds`, `t21r5r4_cm_of_family`), nor are `f ≥ 0`, `supp f ⊆ R`,
   `R ⊆ K` (from the tie and the zone).

Main results: `t21r5r4f_fieldInputsN_of_fieldInputs` (bridge to the member-indexed chain) and
**`t21r5r4f_steps_of_fieldInputs`** (`T21R5R4FSteps` from the field inputs).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 S19 LQGMetric.MetricGeometry

/-! ### The family certificate -/

/-- `64^j > 0` (the label scale of `s20chAff`). -/
theorem t21r5r4f_pos64 (j : ℤ) : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j

/-- **One member's part of the certificate at `(z, j)`: Proposition 13.42's output at the label**,
verbatim the per-profile conclusion of `s20_prop1342_atLabels` (`S20/S20Chain.lean:294`, the form of
`S20.finite_family_at_center_scale`) at `r = 64^j` for the member's profile `f = P.prof`, moved by
`A = s20chAff : x ↦ z + 64^j x`: the insertion gain `s_j·gain` on the moved coded crossings, and the
local chronological contract at weight `exp(−ξ f) ∘ A⁻¹` in `A '' U`, `A '' W`
(`U = {1 < ‖·‖_∞ < 15/4}`, `W = {‖·‖_∞ < 4}`), ratio `c₁`, threshold `s_j·b₀` and **prescribed**
inactive budget `s_j·ε₀`, `s_j = s21Unit p (64^j) z g`. -/
def T21R5MemberCert (p : Parameters) (P : T21R5ProfileShape p.d) (D E : ExtMetric (Space p.d))
    (g : Distribution p.d) (gain c₁ b₀ ε₀ : ℝ) (z : Space p.d) (j : ℤ) : Prop :=
  S20.InsertionGain D (S20.discount p.ξ.1 P.prof ∘ (s20chAff (t21r5r4f_pos64 j) z).toEquiv.symm)
      (fun P' => S20.CodedCrossing (s20chCodes p.d)
        ((s20chAff (t21r5r4f_pos64 j) z).toEquiv.symm ∘ P'))
      (s21Unit p ((64 : ℝ) ^ j) z g * gain) ∧
    S20.LocalChronologicalContract E D
      (S20.discount p.ξ.1 P.prof ∘ (s20chAff (t21r5r4f_pos64 j) z).symm)
      (P.prof ∘ (s20chAff (t21r5r4f_pos64 j) z).symm)
      (s20chAff (t21r5r4f_pos64 j) z '' s20chU p.d) (s20chAff (t21r5r4f_pos64 j) z '' s20W p.d) c₁
      (s21Unit p ((64 : ℝ) ^ j) z g * b₀) (s21Unit p ((64 : ℝ) ^ j) z g * ε₀)

/-- **The label certificate** (Q45 + R5′ + T3c-CertDensity's locality): (a″) the lower crossing
of the gap annulus `{ρS ≤ ‖·−z‖_∞/64^j ≤ ρX}` around every member's support (quantile `aX`),
(b) the thin-shell contract (shells `64^j·Rsh k`, arm charge `εA`, series `≤ Hr`), and (c) the
label's **construction event** `Wc g z j` (Proposition 13.42's annular high-probability event; the
bundle asks it local on `t21r5w2VB 5` with a marginal, `T21R5W2LocalClause`, and that it implies some
member's `T21R5MemberCert`, `T21R5ConstructionImplies`). All three clauses are local on annuli about
the label, so T3c's `t21r5w2g_certDensityB_bundle` applies to `Cert := T21R5LabelCertF`. -/
def T21R5LabelCertF (p : Parameters) (ρS ρX : ℝ)
    (Wc : Distribution p.d → Space p.d → ℤ → Prop) (D E : ExtMetric (Space p.d))
    (g : Distribution p.d) (aX εA qR Hr : ℝ) (Rsh : ℕ → ℝ) (z : Space p.d) (j : ℤ) : Prop :=
  (∀ x y : Space p.d, cubicalRadius (x - z) ≤ ρS * (64 : ℝ) ^ j →
      ρX * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (aX * s21Unit p ((64 : ℝ) ^ j) z g) ≤ E (x, y)) ∧
  S21BShellContract D E z (fun k => (64 : ℝ) ^ j * Rsh k) εA (s21Unit p ((64 : ℝ) ^ j) z g)
    qR Hr ∧
  Wc g z j

/-- **The construction event implies the family contract** (deterministic; Prop. 13.42's proof,
4953–4954): at every field and label where `Wc` holds, some member of the family carries
`T21R5MemberCert` for the rules `(Dcomp, Ecan)`. -/
def T21R5ConstructionImplies (p : Parameters) (Ecan Dcomp : Rule p) {nF : ℕ}
    (Fam : Fin nF → T21R5ProfileShape p.d) (Wc : Distribution p.d → Space p.d → ℤ → Prop)
    (gain c₁ b₀ ε₀ : ℝ) : Prop :=
  ∀ g z j, Wc g z j → ∃ κ : Fin nF,
    T21R5MemberCert p (Fam κ) (Dcomp g).toExtMetric (Ecan g).toExtMetric g gain c₁ b₀ ε₀ z j

/-! ### The field inputs -/

open Classical in
/-- **Field 3's field inputs, final retype** (copy of `T21R5cFieldInputsR4T`,
`S21/T21R5R4Steps.lean:489`, changed in exactly these ways): (1) the step data are indexed by bins
with a member, `(b, κ)`, and are member `κ`'s profiles on the zone (stated for every `ε e b`); the
insertion clause asks the lower-count inputs only on subsets `V'` of labels certified for the bin's
member (`T21R5MemberCert`); (2) the zone is `t21r5r4Zone p γ₁ γ₂` (collar gap) and
`9 εS ≤ 2 min(r₁−γ₁, γ₂−r₂)`; (3) the tie over the family with R5′'s quantile `aX`; (4) R5′: the
events `N ∪ eventCap` at the charge annulus `(ρS, ρX)`; dropped (proved): `AV`, the shift clause,
the CM clause, `f ≥ 0`, `supp f ⊆ R`, `R ⊆ K`. -/
def T21R5cFieldInputsR4F (p : Parameters) (Ecan Dcomp : Rule p)
    (C AH κ lam bexp ℓ₀ ρm r₁ r₂ γ₁ γ₂ : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ)
    {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d) (ρS ρX gain aX εA cR qR Hr c₁ b₀ ε₀ : ℝ)
    (Rsh : ℕ → ℝ) : Prop :=
  ∃ (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → T21R5cFieldData p.d)
    (m : ℕ) (aD : ℝ),
    0 < C ∧ 0 ≤ c₁ ∧ c₁ < C ∧ 0 < cR ∧ cR < C ∧ qR < 1 ∧ 0 ≤ Hr ∧ 0 < b₀ ∧
    0 < gain ∧ C * gain ≤ 1 + (1 - qR) * Hr ∧ 0 ≤ ε₀ ∧ ε₀ < C * gain / 16 ∧
    0 < aX ∧ 0 < aD ∧
    -- (3) the charge tie over the family (QAUDIT-9 §G2.4 with R5′'s quantile)
    (∀ κ' y, aD * C ≤ Real.exp (-(p.ξ.1 * (Fam κ').prof y)) * aX) ∧
    -- (2) the zone at the collar gap: the labels' working balls stay in `(γ₁, γ₂)`
    9 * εS ≤ 2 * (r₁ - γ₁) ∧ 9 * εS ≤ 2 * (γ₂ - r₂) ∧
    -- the error exponent beats the bins: `δ/q ≤ 2 εS^(bexp - B₀)` (`t21r5c_error_le`)
    0 ≤ 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) ∧
    2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) ≤ bexp ∧ εS ≤ 1 ∧
    2 * εS ^ (bexp - (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))) ≤ min 1 (C * gain / 4) ∧
    -- (4) R5′: the capped events at the gap annulus are null-measurable
    (∀ ε e b Z, NullMeasurableSet ((X ε e b).N ∪ (X ε e b).eventCap C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1)
      (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (fun _ k => (64 : ℝ) ^ b.1.2 * Rsh k)
      (fun _ => (64 : ℝ) ^ b.1.2) ρS ρX aD AH Z) ((normLGFLaw p.d).map id)) ∧
    -- (1) the step data at `(b, κ)` are member `κ`'s profiles on the zone
    (∀ ε e b i, (X ε e b).f i =
      if i ∈ t21r5r4Zone p γ₁ γ₂ b.1 then (Fam b.2).atLabel i b.1.2 else fun _ => 0) ∧
    (∀ ε e b i, (X ε e b).R i = if i ∈ t21r5r4Zone p γ₁ γ₂ b.1 then
      {y | cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.1.2} else ∅) ∧
    (∀ ε e b Z x, (X ε e b).Fz Z x = ∑ i ∈ Z, (X ε e b).f i x) ∧
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b : (ℕ × ℤ) × Fin nF, b.1 ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
      -- the data at every field are the rules' endpoint problem
      (∀ G, (X ε e b).Dm G = (Dcomp G).toExtMetric) ∧
      (∀ G, (X ε e b).Em G = (Ecan G).toExtMetric) ∧
      (X ε e b).K = cappedConstraint (0 : Space p.d) 1 ∧
      (∀ G, (X ε e b).K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
        (HigherDimLFPP.ratPt e.1) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
        (HigherDimLFPP.ratPt e.2) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).Sf G = s21Unit p 1 0 G) ∧ (X ε e b).δ = ε ^ bexp ∧
      (X ε e b).gain = gain ∧
      (∀ Z G, (X ε e b).Dz Z G = (Dcomp (addFun G (-(X ε e b).Fz Z))).toExtMetric) ∧
      -- the colours are the grid residues mod `m+1`; each region is near its label
      (X ε e b).col = t21r5cGridCol p.d m ((64 : ℝ) ^ b.1.2 / 4) ∧
      (∀ i ∈ s21BinUniverse p.d b.1, ∀ y ∈ (X ε e b).R i, ∀ l,
        |y l - i l| < (m + 1) * ((64 : ℝ) ^ b.1.2 / 4) / 2) ∧
      -- the rules' exponent
      (X ε e b).ξ = p.ξ.1 ∧
      -- the exceptional set is null; the shifts have zero unit-sphere mean
      normLGFLaw p.d (X ε e b).N = 0 ∧
      (∀ Z ⊆ s21BinUniverse p.d b.1, ∫ u, (X ε e b).Fz Z u ∂(unitSphereProb p.d) = 0) ∧
      -- the local units are sphere units capped at `2qS`; monochromatic shifts have zero mean on
      -- the spheres (`rad j = 64^{b.2}`)
      ((∀ j G, (X ε e b).sf j G =
          min (s21Unit p ((64 : ℝ) ^ b.1.2) j G) (2 * (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 G)) ∧
        ∀ Z ⊆ s21BinUniverse p.d b.1, (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) →
          ∀ j ∈ Z, ∫ u, (X ε e b).Fz Z (j + (64 : ℝ) ^ b.1.2 • u) ∂(unitSphereProb p.d) = 0) ∧
      -- SV-21.10–.13's lower-count inputs on the labels certified for the bin's member
      (∀ g (V V' : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b.1 → V' ⊆ V →
        T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b.1 V →
        (∀ j ∈ V', T21R5MemberCert p (Fam b.2) (Dcomp g).toExtMetric (Ecan g).toExtMetric g
          gain c₁ b₀ ε₀ j b.1.2) →
          id g ∉ (X ε e b).N →
        ∀ I ⊆ V', I.Nonempty → (∃ c, ∀ x ∈ I, (X ε e b).col x = c) →
          T21R5cSubsetRest' (X ε e b) ((2 : ℝ)⁻¹ ^ b.1.1) cR εA qR Hr ε₀ c₁ b₀
            (fun _ k => (64 : ℝ) ^ b.1.2 * Rsh k) g I)

/-! ### The bridge to the member-indexed chain -/

open Classical in
/-- **The R4F field inputs give the member-indexed chain's inputs** (copy of
`t21r5r4_fieldInputsN_of_fieldInputs`, `S21/T21R5R4Steps.lean:600`): Weyl failures into `N`; the CM
clause over the finite family (`t21r5r4_cm_of_family`, bound `Σ_κ |M₁(κ)|`); `f ≥ 0`, `supp f ⊆ R`,
`R ⊆ K` from the tie and the zone (`1 ≤ γ₁`, `γ₂ ≤ 4`); the selection from the certificate's member
(`Sel` = `T21R5MemberCert` of the bin's member at the bin's scale); R5′'s shift clause by T4d-R4's
`t21r5r4_shiftRestCap_holds` (zone radii `(γ₁, γ₂)`, F3-U, shape `Fam κ`, `AV = (m+1)^d·A_H/a_D`); the
shell geometry as in the original with `(Fam κ).ρ₂ = ρS < Rsh 0`; the base field's crossings of the gap
annulus `(ρS, ρX)` from the certificate's clause (a″) and the bin class. -/
theorem t21r5r4f_fieldInputsN_of_fieldInputs (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm r₁ r₂ γ₁ γ₂ εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ) {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    {ρS ρX gain aX εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    {Wc : Distribution p.d → Space p.d → ℤ → Prop}
    (hEs : Strong p Ecan) (hDs : Strong p Dcomp)
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hVU₁ : V₁ ⊆ U₁) (hVU₂ : V₂ ⊆ U₂)
    (hU₁γ : ∀ x ∈ U₁, cubicalRadius (x - 0) ≤ γ₁) (hU₂γ : ∀ x ∈ U₂, γ₂ ≤ cubicalRadius (x - 0))
    (hV₁K : V₁ ⊆ cappedConstraint 0 1) (hV₂K : V₂ ⊆ cappedConstraint 0 1)
    (hγ₁ : 1 ≤ γ₁) (hγ : γ₁ < γ₂) (hγ₂ : γ₂ ≤ 4) (hAH : 0 ≤ AH)
    (hεA : 0 < εA) (hqRe : qR = εA / (cR + εA))
    (hRsh : StrictMono Rsh) (hRsh' : ∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4)
    (hFamρ : ∀ κ', (Fam κ').ρ₂ = ρS) (hρRsh : ρS < Rsh 0) (hρX : ρS < ρX) (hρX4 : ρX < 4)
    (hcert : ∀ g z j, Work g z j → T21R5LabelCertF p ρS ρX Wc (Dcomp g).toExtMetric
      (Ecan g).toExtMetric g aX εA qR Hr Rsh z j)
    (himp : T21R5ConstructionImplies p Ecan Dcomp Fam Wc gain c₁ b₀ ε₀)
    (h : T21R5cFieldInputsR4F p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ γ₁ γ₂ W₁ W₂ V₁ V₂ U₁ U₂
      Work Jf εS Fam ρS ρX gain aX εA cR qR Hr c₁ b₀ ε₀ Rsh) :
    T21R5R4FFieldInputsN p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS nF
      (fun _ _ b g j => T21R5MemberCert p (Fam b.2) (Dcomp g).toExtMetric (Ecan g).toExtMetric g
        gain c₁ b₀ ε₀ j b.1.2) := by
  obtain ⟨X, m, aD, hC, hc₁, hc₁C, hc, hcC, hqR, hHr, hb₀, hgain, hA, hε₀0, hε₀, haX, haD,
    htie, hzS₁, hzS₂, hB0, hBb, hεS1, hεSb, hEv, hfP, hRP, hFz, hrange⟩ := h
  -- the CM clause over the finite family
  set MF : ℝ := ∑ κ' : Fin nF, |(Fam κ').M₁| with hMFdef
  have hMF : ∀ κ', (Fam κ').M₁ ≤ MF := fun κ' => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun κ'' => |(Fam κ'').M₁|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ κ'))
  obtain ⟨M₁, hM₁, hprof⟩ := t21r5r4_cm_of_family
    (Y := ℝ × ((Fin p.d → ℚ) × (Fin p.d → ℚ)) × ((ℕ × ℤ) × Fin nF))
    (fun y => (X y.1 y.2.1 y.2.2).f) (M := MF) (fun y i => by
      rw [hfP]
      split_ifs
      · exact Or.inr ⟨(Fam y.2.2.2).prof, i, y.2.2.1.2, (Fam y.2.2.2).cont,
          (Fam y.2.2.2).cm.mono (hMF _), rfl⟩
      · exact Or.inl rfl)
  have hprof' : ∀ ε e b i, Continuous ((X ε e b).f i) ∧ IsCMBounded ((X ε e b).f i) M₁ :=
    fun ε e b i => hprof (ε, e, b) i
  have hF : ∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ ε e b (Z : Finset (Space p.d)), Z.card ≤ k →
      IsCMBounded ((X ε e b).Fz Z) M := fun k => ⟨k * M₁, by positivity, fun ε e b Z hZ => by
    have hsum := IsCMBounded.sum Z (fun i _ => (hprof' ε e b i).1) (fun i _ => (hprof' ε e b i).2)
    have hfun : (fun x => ∑ i ∈ Z, (X ε e b).f i x) = ⇑((X ε e b).Fz Z) :=
      funext fun x => (hFz ε e b Z x).symm
    rw [hfun] at hsum
    refine hsum.mono ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) hM₁⟩
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set WF : Set (DistRd p.d) := {g | ¬ ∀ f : C(Space p.d, ℝ), ∀ x y, Dcomp (addFun g f) (x, y) =
    (Dcomp g).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y)} with hWF
  have hWF0 : normLGFLaw p.d WF = 0 := ae_iff.mp (hDs.2.1.weyl (normLGFLaw p.d) id hplus)
  have hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ := fun x hx => hU₁γ x (hVU₁ hx)
  have hV₂γ : ∀ x ∈ V₂, γ₂ ≤ cubicalRadius (x - 0) := fun x hx => hU₂γ x (hVU₂ hx)
  refine ⟨fun ε e b => { X ε e b with N := (X ε e b).N ∪ WF }, (m + 1) ^ p.d, c₁, b₀, cR, qR,
    Hr, (m + 1) ^ p.d * AH / aD, gain, ε₀, εA, aX, aD, ρS, ρX,
    fun b _ k => (64 : ℝ) ^ b.1.2 * Rsh k, fun b _ => (64 : ℝ) ^ b.1.2,
    fun b _ => 15 / 4 * (64 : ℝ) ^ b.1.2, hC, hc₁, hc₁C, hc, hcC, hqR, hHr, hb₀,
    Nat.one_le_pow _ _ m.succ_pos, hgain, hA, by positivity, hε₀0, hε₀, hεA, hqRe, haX, haD,
    fun ε e b Z => ?_, hF, ?_, ?_⟩
  · -- null-measurability: the Weyl failures are null
    have hset : ({ X ε e b with N := (X ε e b).N ∪ WF } : T21R5cFieldData p.d).eventNC C c₁ b₀
        ((2 : ℝ)⁻¹ ^ b.1.1) (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr
        (fun _ k => (64 : ℝ) ^ b.1.2 * Rsh k) (fun _ => (64 : ℝ) ^ b.1.2) ρS ρX aD AH Z =
        ((X ε e b).N ∪ (X ε e b).eventCap C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (fun _ k => (64 : ℝ) ^ b.1.2 * Rsh k)
          (fun _ => (64 : ℝ) ^ b.1.2) ρS ρX aD AH Z) ∪ WF := by
      show ((X ε e b).N ∪ WF) ∪ (X ε e b).eventCap C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (fun _ k => (64 : ℝ) ^ b.1.2 * Rsh k)
          (fun _ => (64 : ℝ) ^ b.1.2) ρS ρX aD AH Z = _
      exact Set.union_right_comm _ _ _
    rw [hset]
    refine (hEv ε e b Z).union (NullMeasurableSet.of_null ?_)
    rw [Measure.map_id]
    exact hWF0
  · -- Q45: every label of the bin data carries some member's certificate
    intro ε _ e _ b _ g V _ hbin j hj
    obtain ⟨-, -, -, Lq, Qp, -, -, -, -, -, -, -, -, F, hF1, -, -, hVF⟩ := hbin
    rw [hVF] at hj
    obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hiF', hbinI⟩ := Finset.mem_filter.mp hiF
    have hi1 : i.1 = b.2 := (Prod.ext_iff.mp hbinI).2
    obtain ⟨-, hW⟩ := hF1 i hiF'
    obtain ⟨-, -, hWc⟩ := hcert g i.2 i.1 hW
    obtain ⟨κ', hκ'⟩ := himp g i.2 i.1 hWc
    rw [hi1] at hκ'
    exact ⟨κ', hκ'⟩
  · intro ε hε e he b hb
    obtain ⟨hDm, hEm, hK, hK₁, hK₂, hSf, hδ, hgX, hDz, hcolX, hRloc, hξ, hNnull, hmean,
      ⟨hsf, hmeanL⟩, hsubI⟩ := hrange ε hε e he b hb
    have herr : (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1.1 ≤
        2 * εS ^ (bexp - (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))) := by
      rw [hδ]
      exact t21r5c_error_le hB0 hBb hε.1 hε.2 hεS1 hb
    have hRdisj : ∀ c, (↑((s21BinUniverse p.d b.1).filter fun x => (X ε e b).col x = c) :
        Set (Space p.d)).PairwiseDisjoint (X ε e b).R := fun c => by
      rw [hcolX]
      exact t21r5cGridCol_disjoint m (by positivity) _ _ hRloc c
    have hcol : ∀ i ∈ s21BinUniverse p.d b.1, (X ε e b).col i < (m + 1) ^ p.d := fun i _ => by
      rw [hcolX]
      exact t21r5cGridCol_lt _ _ _ _
    have h64 : (0 : ℝ) < (64 : ℝ) ^ b.1.2 := by positivity
    have hfX := hfP ε e b
    have hRX := hRP ε e b
    -- a label with a nonempty support is in the zone
    have hzone : ∀ j, (s21BSupp (X ε e b).f j).Nonempty → j ∈ t21r5r4Zone p γ₁ γ₂ b.1 := by
      intro j ⟨x, hx⟩
      by_contra hz
      have hx' : 0 < (X ε e b).f j x := hx
      rw [hfX j, ite_eq_right hz] at hx'
      exact lt_irrefl _ hx'
    -- from the tie and the zone: `f ≥ 0`, `supp f ⊆ R`, `R ⊆ K`
    have hf : ∀ i x, 0 ≤ (X ε e b).f i x := fun i x => by
      rw [hfX i]
      split_ifs
      · exact (Fam b.2).nonneg _
      · exact le_rfl
    have hsuppR : ∀ i, s21BSupp (X ε e b).f i ⊆ (X ε e b).R i := fun i x hx => by
      have hx' : 0 < (X ε e b).f i x := hx
      obtain ⟨hz, hle⟩ := t21r5r4_pos_supp (Fam b.2) hfX hx'
      rw [hRX i, ite_eq_left hz]
      show cubicalRadius (x - i) < 4 * (64 : ℝ) ^ b.1.2
      have h4 := (Fam b.2).lt_four
      nlinarith
    have hRK : ∀ i ∈ s21BinUniverse p.d b.1, (X ε e b).R i ⊆ (X ε e b).K := fun i _ y hy => by
      rw [hRX i] at hy
      split_ifs at hy with hz
      · have hy' : cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.1.2 := hy
        have hzz := ((Finset.mem_filter.mp hz).2 y hy')
        rw [hK]
        exact ⟨by linarith [hzz.1], by linarith [hzz.2]⟩
      · exact absurd hy (Set.notMem_empty y)
    -- R5′'s shift clause (T4d-R4)
    have hrest := t21r5r4_shiftRestCap_holds p Ecan Dcomp hEs hDs (Fam b.2) (r₁ := γ₁)
      (r₂ := γ₂) (ρX := ρX) hγ₁ hγ (by rw [hFamρ]; exact hρX) hρX4 m b.1 (X ε e b) hV₁c hV₂c
      hU₁c hU₂c hVU₁ hVU₂ hU₁γ hU₂γ hV₁K hV₂K (C := C) (c₁ := c₁) (b₀ := b₀)
      (q := (2 : ℝ)⁻¹ ^ b.1.1) (κ := C * gain / (4 * (1 + (1 - qR) * Hr))) (cR := cR) (εA := εA)
      (qR := qR) (Hr := Hr) (by positivity) haD hAH (fun _ k => (64 : ℝ) ^ b.1.2 * Rsh k) hDm hEm
      hDz hK hK₁ hK₂ hSf hfX hRX (hFz ε e b) hcolX hRloc
    rw [hFamρ] at hrest
    refine ⟨hDm, hEm, hK, hK₁, hK₂, hSf, hδ, hgX, hDz, hf, hsuppR, hRK, hRdisj, hcol,
      herr.trans (hεSb.trans (min_le_left _ _)), herr.trans (hεSb.trans (min_le_right _ _)), hξ,
      fun i => (hprof' ε e b i).1, hFz ε e b, ?_, ?_, ?_, ?_, ?_, ?_, hrest,
      measure_union_null hNnull hWF0, hmean, ⟨fun _ => (64 : ℝ) ^ b.1.2, fun _ _ => h64, hsf,
        hmeanL⟩,
      fun g hg => not_not.mp fun hw => hg (Or.inr hw),
      fun g V V' hVU hV'V hbin hsel hN =>
        ⟨hsubI g V V' hVU hV'V hbin hsel fun hg => hN (Or.inl hg), ?_⟩⟩
    · -- the shells increase
      intro j _ a c hac
      exact mul_lt_mul_of_pos_left (hRsh hac) h64
    · -- the shells stay below `Rinf = 15/4·64^{b.2}`
      intro j _ k
      show (64 : ℝ) ^ b.1.2 * Rsh k < 15 / 4 * (64 : ℝ) ^ b.1.2
      have := mul_lt_mul_of_pos_left (hRsh' k).2 h64
      linarith
    · -- the hollow band lies in the working ball
      intro j _ hne x _ hx1
      have hj := hzone j hne
      show x ∈ (X ε e b).R j
      rw [hRX j, ite_eq_left hj]
      show cubicalRadius (x - j) < 4 * (64 : ℝ) ^ b.1.2
      have : cubicalRadius (x - j) < 15 / 4 * (64 : ℝ) ^ b.1.2 := hx1
      linarith
    · -- the support lies inside the first shell
      intro j _ x hx
      have hx' : 0 < (X ε e b).f j x := hx
      obtain ⟨-, hle⟩ := t21r5r4_pos_supp (Fam b.2) hfX hx'
      rw [hFamρ] at hle
      show cubicalRadius (x - j) < (64 : ℝ) ^ b.1.2 * Rsh 0
      have h2 := mul_lt_mul_of_pos_left hρRsh h64
      linarith
    · -- the endpoint sets lie outside the working ball
      intro G j _ hne x hx
      have hj := (Finset.mem_filter.mp (hzone j hne)).2
      show 15 / 4 * (64 : ℝ) ^ b.1.2 < cubicalRadius (x - j)
      by_contra hle
      push Not at hle
      have hin := hj x (by linarith)
      rcases hx with hx | hx
      · have hx1 : x ∈ (X ε e b).K₁f G := hx
        rw [hK₁ G] at hx1
        linarith [hV₁γ x hx1.1, hin.1]
      · have hx1 : x ∈ (X ε e b).K₂f G := hx
        rw [hK₂ G] at hx1
        linarith [hV₂γ x hx1.1, hin.2]
    · -- one profile's discount is at least `aD C / aX` (the tie; `e^0 = 1` off the zone)
      intro i x
      show aD * C ≤ Real.exp (-((X ε e b).ξ * (X ε e b).f i x)) * aX
      rw [hξ, hfX i]
      split_ifs with hi
      · exact htie b.2 (((64 : ℝ) ^ b.1.2)⁻¹ • (x - i))
      · have h0 := htie b.2 0
        have h1 : Real.exp (-(p.ξ.1 * (Fam b.2).prof 0)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p.ξ.2.le ((Fam b.2).nonneg 0)))
        have h2 := mul_le_mul_of_nonneg_right h1 haX.le
        simp only [mul_zero, neg_zero, Real.exp_zero, one_mul]
        linarith
    · -- the base field's crossings of the gap annulus: certificate (a″) and the bin class
      intro j hj
      obtain ⟨-, -, -, Lq, Qp, -, -, -, -, -, -, -, -, F, hF1, -, -, hVF⟩ := hbin
      have hj' := hV'V hj
      rw [hVF] at hj'
      obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hj'
      obtain ⟨hiF', hbinI⟩ := Finset.mem_filter.mp hiF
      have hi1 : i.1 = b.1.2 := (Prod.ext_iff.mp hbinI).2
      have hi2 := (Prod.ext_iff.mp hbinI).1
      obtain ⟨-, hW⟩ := hF1 i hiF'
      have hc := (hcert g i.2 i.1 hW).1
      rw [hi1] at hc hi2
      have hs : 0 < s21Unit p ((64 : ℝ) ^ b.1.2) i.2 g := by
        unfold s21Unit
        exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr h64.ne') _) (Real.exp_pos _)
      have hS : 0 < s21Unit p 1 0 g := by
        unfold s21Unit
        simp only [abs_one, Real.one_rpow, one_mul]
        exact Real.exp_pos _
      exact ⟨s21Unit p ((64 : ℝ) ^ b.1.2) i.2 g, t21r5r4_unit_ge_of_bin hs hS hi2,
        fun x y hx hy => hc x y hx hy⟩

open Classical in
/-- **Target: the member-indexed step clauses from the R4F field inputs** (copy of
`t21r5r4_steps_of_fieldInputs`): `t21r5r4f_fieldInputsN_of_fieldInputs`, then
`t21r5r4f_steps_of_fieldInputsN`. Side hypotheses: positive occupation exponent, strong rules,
`E ≤ C D` a.s., the collar data (compact, F3-U, in `K`), `1 ≤ γ₁ < γ₂ ≤ 4`, `A_H ≥ 0`, the
certificate's constants and shells, the family's common outer radius `ρS < Rsh 0`, R5′'s
`ρS < ρX < 4`, and the family certificate of every working label. -/
theorem t21r5r4f_steps_of_fieldInputs (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ γ₁ γ₂ εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ) {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    {ρS ρX gain aX εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    {Wc : Distribution p.d → Space p.d → ℤ → Prop}
    (hθ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2)
    (hEs : Strong p Ecan) (hDs : Strong p Dcomp)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hVU₁ : V₁ ⊆ U₁) (hVU₂ : V₂ ⊆ U₂)
    (hU₁γ : ∀ x ∈ U₁, cubicalRadius (x - 0) ≤ γ₁) (hU₂γ : ∀ x ∈ U₂, γ₂ ≤ cubicalRadius (x - 0))
    (hV₁K : V₁ ⊆ cappedConstraint 0 1) (hV₂K : V₂ ⊆ cappedConstraint 0 1)
    (hγ₁ : 1 ≤ γ₁) (hγ : γ₁ < γ₂) (hγ₂ : γ₂ ≤ 4) (hAH : 0 ≤ AH)
    (hεA : 0 < εA) (hqRe : qR = εA / (cR + εA))
    (hRsh : StrictMono Rsh) (hRsh' : ∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4)
    (hFamρ : ∀ κ', (Fam κ').ρ₂ = ρS) (hρRsh : ρS < Rsh 0) (hρX : ρS < ρX) (hρX4 : ρX < 4)
    (hcert : ∀ g z j, Work g z j → T21R5LabelCertF p ρS ρX Wc (Dcomp g).toExtMetric
      (Ecan g).toExtMetric g aX εA qR Hr Rsh z j)
    (himp : T21R5ConstructionImplies p Ecan Dcomp Fam Wc gain c₁ b₀ ε₀)
    (h : T21R5cFieldInputsR4F p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ γ₁ γ₂ W₁ W₂ V₁ V₂ U₁ U₂
      Work Jf εS Fam ρS ρX gain aX εA cR qR Hr c₁ b₀ ε₀ Rsh) :
    T21R5R4FSteps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS
      nF :=
  t21r5r4f_steps_of_fieldInputsN p Ecan Dcomp W₁ W₂ V₁ V₂ U₁ U₂ Work Jf _ hθ hEs hV₁K hV₂K hcomp
    (t21r5r4f_fieldInputsN_of_fieldInputs p Ecan Dcomp W₁ W₂ V₁ V₂ U₁ U₂ Work Jf Fam hEs hDs
      hV₁c hV₂c hU₁c hU₂c hVU₁ hVU₂ hU₁γ hU₂γ hV₁K hV₂K hγ₁ hγ hγ₂ hAH hεA hqRe hRsh hRsh'
      hFamρ hρRsh hρX hρX4 hcert himp h)

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4f_fieldInputsN_of_fieldInputs
#print axioms PositiveQMetric.t21r5r4f_steps_of_fieldInputs
