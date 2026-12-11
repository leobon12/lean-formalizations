import PositiveQMetric.S21.T21R5R4Steps
import PositiveQMetric.S21.T21R5R4Shift

/-!
# R7-F3Final (1/4): field 3's step chain with member-indexed bins and the capped event (R5′)

Ruling Q45: Proposition 13.42 gives a finite deterministic profile family `Fam : Fin nF → shape`,
fixed before the labels, and for each working label **some** member with the chronological contract
at weight `exp(−ξ f)`. The counting shifts `F_Z` of SV-21.14–.17 must be deterministic for each
output set `Z`, so the member of a label cannot be read off the sample inside `F_Z`. This file
indexes the step data by **bins with a member**, `b' = (b, κ) : (ℕ × ℤ) × Fin nF`. The step data at
`b'` use member `κ` for every zone label, which is the single-shape format of T5-R4Chain once per
member. At a field `g` with bin data `V`, every label of `V` is certified for some member
(`Sel`); pigeonhole picks a member `κm` whose certified labels `V' ⊆ V` satisfy
`|V| ≤ nF·|V'|`, and the output map runs on `V'` (factor `nF` in the density, absorbed in the
transfer's `v₀`).

Copies of T5-R4Chain's layers (`S21/T21R5R4StepsCount.lean`, `S21/T21R5R4Steps.lean`):
* `T21R5R4FSteps` (copy of `T21R5R4Steps`): bins `(ℕ × ℤ) × Fin nF`; the output map returns the
  member and the certified subset;
* `T21R5R4FFieldOutputs`, `t21r5r4f_steps_of_fieldOutputs` (copies of `T21R5R4FieldOutputs`,
  `t21r5r4_steps_of_fieldOutputs`): output events `N ∪ eventCap` (R5′: T4d-R4's capped event);
  SV-21.14 only on the capped event (if no capped output exists, the shifted count is `0`);
* `T21R5R4FFieldInputsN`, `t21r5r4f_fieldOutputs_of_fieldInputsN` (copy of
  `t21r5r4_steps_of_fieldInputsN`): the shift clause is `T21R5cShiftRestCap` (R5′); the insertion
  clause runs on the certified subset `V'`; the cap of the outputs at the base field comes from the
  bin data's cap (`t21r5r4f_setDist_weighted_le`: discounting only shortens).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 S19 LQGMetric.MetricGeometry

/-! ### Deterministic lemmas -/

/-- R5′'s output events with the exceptional set. -/
def T21R5cFieldData.eventNC {d : ℕ} (X : T21R5cFieldData d) (C c₁ b₀ q κ cR εA qR Hr : ℝ)
    (Rsh : Space d → ℕ → ℝ) (rad : Space d → ℝ) (ρ₁ ρ₂ aD AH : ℝ)
    (Z : Finset (Space d)) : Set (DistRd d) :=
  X.N ∪ X.eventCap C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD AH Z

/-- **Discounting only shortens the endpoint problem**: for a Weyl weight at most `1`,
`D_w[K](K₁,K₂) ≤ D[K](K₁,K₂)` (`s21B_setDist_weighted`, `weightedDistOn_mono_weight`,
`weightedDistOn_one_eq_internalEDist`). -/
theorem t21r5r4f_setDist_weighted_le {α : Type*} (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) (hw1 : ∀ x, w x ≤ 1)
    {K K₁ K₂ : Set α} (hK₁ : K₁ ⊆ K) (hK₂ : K₂ ⊆ K) :
    s21SetDist (D.weighted w hw hpos) K K₁ K₂ ≤ s21SetDist D K K₁ K₂ := by
  rw [s21B_setDist_weighted D w hw hpos hK₁ hK₂]
  unfold s21SetDist
  refine iInf₂_mono fun x _ => iInf₂_mono fun y _ => ?_
  rw [← weightedDistOn_one_eq_internalEDist]
  exact D.weightedDistOn_mono_weight K (fun z _ => hw1 z) (x, y)

/-- **Pigeonhole over the members**: a nonempty finite set whose elements carry members in
`Fin nF` has a member class with at least a `1/nF` fraction of the elements. -/
theorem t21r5r4f_pigeonhole {α : Type*} [DecidableEq α] {nF : ℕ} (V : Finset α)
    (c : α → Fin nF) (hV : V.Nonempty) :
    ∃ κ : Fin nF, (V.card : ℝ) ≤ nF * (V.filter fun j => c j = κ).card := by
  obtain ⟨j, -⟩ := hV
  have hne : (Finset.univ : Finset (Fin nF)).Nonempty := ⟨c j, Finset.mem_univ _⟩
  obtain ⟨κ, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun κ => (V.filter fun j => c j = κ).card) hne
  refine ⟨κ, ?_⟩
  have hsum : V.card = ∑ κ' ∈ (Finset.univ : Finset (Fin nF)),
      (V.filter fun j => c j = κ').card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (c x))
  have hle : V.card ≤ nF * (V.filter fun j => c j = κ).card := by
    rw [hsum]
    calc ∑ κ' ∈ (Finset.univ : Finset (Fin nF)), (V.filter fun j => c j = κ').card
        ≤ ∑ _κ' ∈ (Finset.univ : Finset (Fin nF)), (V.filter fun j => c j = κ).card :=
          Finset.sum_le_sum fun κ' _ => hmax κ' (Finset.mem_univ _)
      _ = nF * (V.filter fun j => c j = κ).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact_mod_cast hle

/-! ### The step clauses with member-indexed bins -/

open Classical in
/-- **`T21R5R4Steps` with member-indexed bins** (copy, `S21/T21R5R4StepsCount.lean:358`): the
output events and shifts are indexed by `(b, κ) : (ℕ × ℤ) × Fin nF`; the label universe and the
bin weight are those of `b`; the output map on bin data `V` at `b` returns a member `κm` and a
subset `V' ⊆ V` with `|V| ≤ nF·|V'|` (its certified labels) and, when `2k ≤ |V'|`, outputs in the
events of `(b, κm)`. -/
def T21R5R4FSteps (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ) (nF : ℕ) :
    Prop :=
  ∃ (r k : ℕ)
    (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → Finset (Space p.d) →
      Set (DistRd p.d))
    (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → Finset (Space p.d) →
      C(Space p.d, ℝ))
    (M α H K κ₂ : ℝ), 1 ≤ k ∧ 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ 0 ≤ κ₂ ∧ (37 : ℝ) ^ p.d ≤ H ∧
    0 ≤ α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
      2 * (p.d : ℝ) * (1 - α) ∧
    Ecost < (α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
      2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) ∧
    -- SV-21.10–.13: the output map on the certified labels of the full bin data
    (∀ ε ∈ Ioo 0 εS, ∀ g e b (V : Finset (Space p.d)),
      e ∈ W₁ ε ×ˢ W₂ ε →
      b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
      V ⊆ s21BinUniverse p.d b → V.Nonempty →
      T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
        (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
      ∃ (κm : Fin nF) (V' : Finset (Space p.d)), V' ⊆ V ∧ (V.card : ℝ) ≤ nF * V'.card ∧
        (2 * k ≤ V'.card → ∃ out : Finset (Space p.d) → Finset (Space p.d),
          ∀ I ∈ V'.powersetCard k, out I ⊆ I ∧ r ≤ (out I).card ∧
            id g ∈ Ev ε e (b, κm) (out I))) ∧
    -- SV-21.17: null-measurability of the output events
    (∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id)) ∧
    -- SV-21.17: invariance of the output events under the pinning constant
    (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b : (ℕ × ℤ) × Fin nF, b.1 ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
      ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
      ∀ Z ∈ (s21BinUniverse p.d b.1).powersetCard m,
        (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔
          addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)) ∧
    -- SV-21.17: Cameron–Martin bound of the counting shifts
    (∀ ε e b Z, IsCMBounded (F ε e b Z) M) ∧
    -- SV-21.14–.16: the shifted count
    (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b : (ℕ × ℤ) × Fin nF, b.1 ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
      ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
      ((((s21BinUniverse p.d b.1).powersetCard m).filter
          (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
        K * ((2 : ℝ)⁻¹ ^ b.1.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)))

open Classical in
/-- **`T21R5R4FieldOutputs` with member-indexed bins and R5′** (copy, `S21/T21R5R4StepsCount.lean:434`):
the output events are `N ∪ eventCap` (cap constant `AH`); SV-21.14 (`T21R5R4ShiftAt`) is asked
only at fields where some nonempty set's shift lies in the capped event; the pinning invariance is
for `eventCap`; new clause `hsel`: at bin data `V`, every label of `V` is certified (`Sel`) for
some member; the insertion clause runs on any subset `V'` of certified labels of one member. -/
def T21R5R4FFieldOutputs (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm r₁ r₂ : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ) (nF : ℕ)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → Distribution p.d →
      Space p.d → Prop) : Prop :=
  ∃ (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → T21R5cFieldData p.d)
    (L k₀ : ℕ) (Cb c₁ b₀ κo cR εA qR Hr AV κi ρ₁ ρ₂ aD : ℝ)
    (Rs : (ℕ × ℤ) × Fin nF → Space p.d → ℕ → ℝ) (radC Rinf : (ℕ × ℤ) × Fin nF → Space p.d → ℝ),
    0 ≤ c₁ ∧ c₁ < Cb ∧ 0 < cR ∧ cR < Cb ∧ qR < 1 ∧ 0 ≤ Hr ∧ 0 < b₀ ∧ 0 < κo ∧ κo ≤ 1 ∧
    0 < κi ∧ κi ≤ 1 ∧ 0 ≤ AV ∧ 0 < εA ∧ qR = εA / (cR + εA) ∧
    (∀ ε e b Z, NullMeasurableSet
      ((X ε e b).eventNC Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD AH
        Z) ((normLGFLaw p.d).map id)) ∧
    (∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ ε e b Z, Z.card ≤ k → IsCMBounded ((X ε e b).Fz Z) M) ∧
    -- Q45: at the bin data every label is certified for some member of the family
    (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      ∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b →
        T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
        ∀ j ∈ V, ∃ κm : Fin nF, Sel ε e (b, κm) g j) ∧
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b : (ℕ × ℤ) × Fin nF, b.1 ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
      (∀ i x, 0 ≤ (X ε e b).f i x) ∧ (∀ i, s21BSupp (X ε e b).f i ⊆ (X ε e b).R i) ∧
      (∀ i ∈ s21BinUniverse p.d b.1, (X ε e b).R i ⊆ (X ε e b).K) ∧
      (∀ c, (↑((s21BinUniverse p.d b.1).filter fun x => (X ε e b).col x = c) :
        Set (Space p.d)).PairwiseDisjoint (X ε e b).R) ∧
      (∀ i ∈ s21BinUniverse p.d b.1, (X ε e b).col i < L) ∧
      0 ≤ (X ε e b).gain ∧ (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1.1 ≤ 1 ∧
      -- the shell side conditions (`t21r5r4_outputPred_of_shell`)
      (∀ G, LowerSemicontinuous (fun xy : Space p.d × Space p.d => (X ε e b).Em G xy)) ∧
      (∀ j ∈ s21BinUniverse p.d b.1, StrictMono (Rs b j)) ∧
      (∀ j ∈ s21BinUniverse p.d b.1, ∀ k, Rs b j k < Rinf b j) ∧
      (∀ j ∈ s21BinUniverse p.d b.1, (s21BSupp (X ε e b).f j).Nonempty →
        ∀ x, Rs b j 0 ≤ linfDist j x → linfDist j x < Rinf b j → x ∈ (X ε e b).R j) ∧
      (∀ j ∈ s21BinUniverse p.d b.1, ∀ x ∈ s21BSupp (X ε e b).f j, linfDist j x < Rs b j 0) ∧
      (∀ G, ∀ j ∈ s21BinUniverse p.d b.1, (s21BSupp (X ε e b).f j).Nonempty →
        ∀ x ∈ (X ε e b).K₁f G ∪ (X ε e b).K₂f G, Rinf b j < linfDist j x) ∧
      -- R5′: SV-21.14 at the fields where a capped output exists
      (∀ᵐ h ∂normLGFLaw p.d, (∃ Z ⊆ s21BinUniverse p.d b.1, Z.Nonempty ∧
          addFun h ((X ε e b).Fz Z) ∈ (X ε e b).eventCap Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) κo cR εA
            qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD AH Z) →
        T21R5R4ShiftAt (X ε e b) Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) κo cR εA qR Hr AV (Rs b) (radC b)
          ρ₁ ρ₂ aD (s21BinUniverse p.d b.1) h) ∧
      (∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b.1).powersetCard m,
        addFun (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N ∧
          shiftNorm (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N) ∧
      (∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b.1).powersetCard m,
        (shiftNorm (id g) ((X ε e b).Fz Z) ∈
            (X ε e b).eventCap Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂
              aD AH Z ↔
          addFun (id g) ((X ε e b).Fz Z) ∈
            (X ε e b).eventCap Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂
              aD AH Z)) ∧
      (∀ k, k₀ ≤ k → ∀ g (V V' : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b.1 → V' ⊆ V →
        2 * k ≤ V'.card →
        T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b.1 V →
        (∀ j ∈ V', Sel ε e b g j) → id g ∉ (X ε e b).N →
        ∀ I ∈ V'.powersetCard k, ∃ Z ⊆ I, κi * k ≤ Z.card ∧
          id g ∈ (X ε e b).eventCap Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) κo cR εA qR Hr (Rs b) (radC b)
            ρ₁ ρ₂ aD AH Z)

open Classical in
/-- **`T21R5R4FSteps` from the field-level outputs** (copy of `t21r5r4_steps_of_fieldOutputs`,
`S21/T21R5R4StepsCount.lean:489`): the output events `N ∪ eventCap`; the output map by pigeonhole
over the members of the labels of `V` (`t21r5r4f_pigeonhole`) and the insertion clause on the
largest member class; the shifted count by `t21r5r4_coloured_count` when a capped output exists
(`eventCap ⊆ event'`), and `0` otherwise. -/
theorem t21r5r4f_steps_of_fieldOutputs (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ) {nF : ℕ}
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → Distribution p.d →
      Space p.d → Prop)
    (hθ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2)
    (h : T21R5R4FFieldOutputs p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf
      εS nF Sel) :
    T21R5R4FSteps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS
      nF := by
  obtain ⟨X, L, k₀, Cb, c₁, b₀, κo, cR, εA, qR, Hr, AV, κi, ρ₁, ρ₂, aD, Rs, radC, Rinf, hc₁,
    hc₁C, hc, hcC, hqR, hHr, hb₀, hκo0, hκo1, hκi, hκi1, hAV, hεA, hqRe, hEv, hF, hsel,
    hrange⟩ := h
  set θ₀ := Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 with hθ₀
  set dd : ℝ := (p.d : ℝ) with hdd
  have hdd0 : 0 ≤ dd := Nat.cast_nonneg _
  have hκθ : 0 < κo * θ₀ := mul_pos hκo0 hθ
  have hden : 0 < κo * θ₀ + 2 * dd := by positivity
  have hfrac : 2 * dd / (κo * θ₀ + 2 * dd) < 1 := (div_lt_one hden).mpr (by linarith)
  have hfrac0 : 0 ≤ 2 * dd / (κo * θ₀ + 2 * dd) := div_nonneg (by positivity) hden.le
  set α := (1 + 2 * dd / (κo * θ₀ + 2 * dd)) / 2 with hα
  have hα0 : 0 < α := by rw [hα]; linarith
  have hα1 : α < 1 := by rw [hα]; linarith
  have hγpos : 0 < α * κo * θ₀ - 2 * dd * (1 - α) := by
    have h1 : 2 * dd / (κo * θ₀ + 2 * dd) < α := by rw [hα]; linarith
    have h2 := (div_lt_iff₀ hden).mp h1
    have h3 : α * κo * θ₀ - 2 * dd * (1 - α) = α * (κo * θ₀ + 2 * dd) - 2 * dd := by ring
    rw [h3]; linarith
  set γ := α * κo * θ₀ - 2 * dd * (1 - α) with hγ
  set k : ℕ := max (max k₀ 1) ⌈(Ecost / γ + 1) / κi⌉₊ with hk
  set r : ℕ := ⌈κi * k⌉₊ with hr
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hκik : Ecost / γ + 1 ≤ κi * k := by
    have h1 : (Ecost / γ + 1) / κi ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hκi] at h1; linarith
  have hrk : κi * k ≤ r := Nat.le_ceil _
  have hrk' : r ≤ k := Nat.ceil_le.mpr (by
    have : κi * (k : ℝ) ≤ 1 * k := mul_le_mul_of_nonneg_right hκi1 (Nat.cast_nonneg _)
    linarith)
  have hr1 : 1 ≤ r := by
    have hpos : 0 < κi * k := mul_pos hκi (by exact_mod_cast hk1)
    have : (0 : ℝ) < r := lt_of_lt_of_le hpos hrk
    exact_mod_cast this
  have hdecay : Ecost < γ * (r : ℝ) := by
    have : Ecost / γ < r := by linarith
    rwa [div_lt_iff₀ hγpos, mul_comm] at this
  set n := ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((Cb - c₁) * b₀)) * k⌋₊ with hn
  obtain ⟨M, hM0, hMb⟩ := hF k
  -- the counting shifts, truncated to at most `k` labels
  refine ⟨r, k,
    fun ε e b Z =>
      (X ε e b).eventNC Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD AH Z,
    fun ε e b Z => if Z.card ≤ k then (X ε e b).Fz Z else 0, M, α, (37 : ℝ) ^ p.d,
    L * ((2 : ℝ) ^ n * (max 1 AV) ^ k), κo, hk1, hα0, hα1, by positivity, hκo0.le, le_rfl,
    hγpos.le, hdecay, ?_, hEv, ?_, ?_, ?_⟩
  · -- SV-21.10–.13: the output map, by pigeonhole over the members and the insertion clause
    intro ε hε g e b V he hb hVU hVne hbin
    have hs := hsel ε hε e he b hb g V hVU hbin
    have : Nonempty (Fin nF) := by
      obtain ⟨j, hj⟩ := hVne
      obtain ⟨κ', -⟩ := hs j hj
      exact ⟨κ'⟩
    choose! cm hcm using hs
    obtain ⟨κm, hκm⟩ := t21r5r4f_pigeonhole V cm hVne
    set V' := V.filter fun j => cm j = κm with hV'
    have hV'V : V' ⊆ V := Finset.filter_subset _ _
    have hV'sel : ∀ j ∈ V', Sel ε e (b, κm) g j := fun j hj => by
      obtain ⟨hjV, hcj⟩ := Finset.mem_filter.mp hj
      rw [← hcj]
      exact hcm j hjV
    refine ⟨κm, V', hV'V, hκm, fun h2k => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hins⟩ := hrange ε hε e he (b, κm) hb
    by_cases hN : id g ∈ (X ε e (b, κm)).N
    · -- on the exceptional set every input set is its own output
      exact ⟨id, fun I hI => ⟨subset_rfl, (Finset.mem_powersetCard.mp hI).2 ▸ hrk', Or.inl hN⟩⟩
    have hI := hins k hk0 g V V' hVU hV'V h2k hbin hV'sel hN
    choose! out hsub hcard hmem using hI
    exact ⟨out, fun I hI => ⟨hsub I hI, Nat.ceil_le.mpr (hcard I hI), Or.inr (hmem I hI)⟩⟩
  · -- pinning invariance
    intro ε hε e he b hb m hm
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hav, hinv, -⟩ := hrange ε hε e he b hb
    filter_upwards [hinv m, hav m] with g hg hav' Z hZ
    have hZk : Z.card ≤ k := (Finset.mem_powersetCard.mp hZ).2.trans_le (Finset.mem_Icc.mp hm).2
    simp only [hZk, ↓reduceIte, T21R5cFieldData.eventNC, Set.mem_union, (hav' Z hZ).1,
      (hav' Z hZ).2, false_or]
    exact hg Z hZ
  · -- Cameron–Martin bounds of the truncated shifts
    intro ε e b Z
    by_cases hZ : Z.card ≤ k
    · simp only [hZ, ↓reduceIte]
      exact hMb ε e b Z hZ
    · simp only [hZ, ↓reduceIte]
      intro φ
      simp only [ContinuousMap.coe_zero, Pi.zero_apply, zero_mul, MeasureTheory.integral_zero,
        abs_zero]
      exact mul_nonneg hM0 (logNorm_nonneg _)
  · -- SV-21.14–.16: the charged shifted count, summed over colour classes
    intro ε hε e he b hb m hm
    obtain ⟨hf, hsuppR, hRK, hRdisj, hcol, hg, herror, hElsc, hRsh, hRinf, hwork, hsupp, hend,
      hae, hav, -, -⟩ := hrange ε hε e he b hb
    obtain ⟨hrm, hmk⟩ := Finset.mem_Icc.mp hm
    filter_upwards [hae, hav m] with g hg' hav'
    have hcongr : ∀ Z ∈ (s21BinUniverse p.d b.1).powersetCard m,
        (addFun (id g) (if Z.card ≤ k then (X ε e b).Fz Z else 0) ∈
          (X ε e b).eventNC Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD AH
            Z ↔
        addFun (id g) ((X ε e b).Fz Z) ∈
          (X ε e b).eventCap Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂
            aD AH Z) := fun Z hZ => by
      simp only [(Finset.mem_powersetCard.mp hZ).2.trans_le hmk, ↓reduceIte,
        T21R5cFieldData.eventNC, Set.mem_union, (hav' Z hZ).1, false_or]
    by_cases hex : ∃ Z ⊆ s21BinUniverse p.d b.1, Z.Nonempty ∧
        addFun (id g) ((X ε e b).Fz Z) ∈ (X ε e b).eventCap Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) κo cR εA
          qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD AH Z
    · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
        (t21r5r4_coloured_count (X ε e b) (s21BinUniverse p.d b.1) L hcol hf hsuppR hRK hRdisj
          hc₁ hc₁C hc hcC hqR hHr hb₀ (by positivity) hκo1 hAV herror hg hElsc hεA hqRe hRsh
          hRinf hwork hsupp hend (id g) (hg' hex) k m hk1 (hr1.trans hrm) hmk)
      intro Z hZ
      rw [Finset.mem_filter] at hZ ⊢
      exact ⟨hZ.1, (X ε e b).eventCap_subset Z ((hcongr Z hZ.1).mp hZ.2)⟩
    · have hempty : (((s21BinUniverse p.d b.1).powersetCard m).filter
          (fun Z => addFun (id g) (if Z.card ≤ k then (X ε e b).Fz Z else 0) ∈
            (X ε e b).eventNC Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂
              aD AH Z)) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun Z hZ hmem => hex ⟨Z,
          (Finset.mem_powersetCard.mp hZ).1, Finset.card_pos.mp ?_, (hcongr Z hZ).mp hmem⟩
        rw [(Finset.mem_powersetCard.mp hZ).2]
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have hq : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ b.1.1 := by positivity
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hq _)

open Classical in
/-- **`T21R5R4FieldInputsN` with member-indexed bins and R5′** (copy, `S21/T21R5R4Steps.lean:196`):
the output events are `N ∪ eventCap` (cap constant `AH`, T4d-R4's R5′); SV-21.14 is
`T21R5cShiftRestCap`; new clause (Q45): at bin data `V` every label is certified (`Sel`) for some
member; the insertion clause asks the lower-count inputs and the base field's crossings only on a
subset `V'` of labels certified for the bin's member. -/
def T21R5R4FFieldInputsN (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm r₁ r₂ : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ) (nF : ℕ)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → Distribution p.d →
      Space p.d → Prop) : Prop :=
  ∃ (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → T21R5cFieldData p.d)
    (L : ℕ) (c₁ b₀ cR qR Hr AV gain ε₀ εA aG aD ρ₁ ρ₂ : ℝ)
    (Rs : (ℕ × ℤ) × Fin nF → Space p.d → ℕ → ℝ) (radC Rinf : (ℕ × ℤ) × Fin nF → Space p.d → ℝ),
    0 < C ∧ 0 ≤ c₁ ∧ c₁ < C ∧ 0 < cR ∧ cR < C ∧ qR < 1 ∧ 0 ≤ Hr ∧ 0 < b₀ ∧ 1 ≤ L ∧
    0 < gain ∧ C * gain ≤ 1 + (1 - qR) * Hr ∧ 0 ≤ AV ∧ 0 ≤ ε₀ ∧ ε₀ < C * gain / 16 ∧
    0 < εA ∧ qR = εA / (cR + εA) ∧ 0 < aG ∧ 0 < aD ∧
    (∀ ε e b Z, NullMeasurableSet ((X ε e b).eventNC C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1)
      (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD AH Z)
      ((normLGFLaw p.d).map id)) ∧
    (∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ ε e b Z, Z.card ≤ k → IsCMBounded ((X ε e b).Fz Z) M) ∧
    -- Q45: at the bin data every label is certified for some member of the family
    (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      ∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b →
        T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
        ∀ j ∈ V, ∃ κm : Fin nF, Sel ε e (b, κm) g j) ∧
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
      -- the deterministic hypotheses of the shifted count
      (∀ i x, 0 ≤ (X ε e b).f i x) ∧ (∀ i, s21BSupp (X ε e b).f i ⊆ (X ε e b).R i) ∧
      (∀ i ∈ s21BinUniverse p.d b.1, (X ε e b).R i ⊆ (X ε e b).K) ∧
      (∀ c, (↑((s21BinUniverse p.d b.1).filter fun x => (X ε e b).col x = c) :
        Set (Space p.d)).PairwiseDisjoint (X ε e b).R) ∧
      (∀ i ∈ s21BinUniverse p.d b.1, (X ε e b).col i < L) ∧
      (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1.1 ≤ 1 ∧ (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1.1 ≤ C * gain / 4 ∧
      -- the profiles: the rules' exponent, continuous, the shifts are their sums
      (X ε e b).ξ = p.ξ.1 ∧ (∀ i, Continuous ((X ε e b).f i)) ∧
      (∀ Z x, (X ε e b).Fz Z x = ∑ i ∈ Z, (X ε e b).f i x) ∧
      -- R4: the shell geometry (`t21r5r4_outputPred_of_shell`, `t21r5r4_subsetRest_of_subsetRest'`)
      (∀ j ∈ s21BinUniverse p.d b.1, StrictMono (Rs b j)) ∧
      (∀ j ∈ s21BinUniverse p.d b.1, ∀ k, Rs b j k < Rinf b j) ∧
      (∀ j ∈ s21BinUniverse p.d b.1, (s21BSupp (X ε e b).f j).Nonempty →
        ∀ x, Rs b j 0 ≤ linfDist j x → linfDist j x < Rinf b j → x ∈ (X ε e b).R j) ∧
      (∀ j ∈ s21BinUniverse p.d b.1, ∀ x ∈ s21BSupp (X ε e b).f j, linfDist j x < Rs b j 0) ∧
      (∀ G, ∀ j ∈ s21BinUniverse p.d b.1, (s21BSupp (X ε e b).f j).Nonempty →
        ∀ x ∈ (X ε e b).K₁f G ∪ (X ε e b).K₂f G, Rinf b j < linfDist j x) ∧
      -- R5: the discount of one profile is at least `aD C / aG`
      (∀ i x, aD * C ≤ Real.exp (-((X ε e b).ξ * (X ε e b).f i x)) * aG) ∧
      -- SV-21.14 (beyond what the rules supply) and the charged visited count, almost surely
      (∀ᵐ h ∂normLGFLaw p.d,
        T21R5cShiftRestCap (X ε e b) C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr AV (Rs b) (radC b) ρ₁ ρ₂ aD AH
          (s21BinUniverse p.d b.1) h) ∧
      -- the exceptional set is null; the shifts have zero unit-sphere mean
      normLGFLaw p.d (X ε e b).N = 0 ∧
      (∀ Z ⊆ s21BinUniverse p.d b.1, ∫ u, (X ε e b).Fz Z u ∂(unitSphereProb p.d) = 0) ∧
      -- the local units are sphere units capped at `2qS`; monochromatic shifts have zero mean on
      -- the spheres
      (∃ rad : Space p.d → ℝ, (∀ j ∈ s21BinUniverse p.d b.1, 0 < rad j) ∧
        (∀ j G, (X ε e b).sf j G =
          min (s21Unit p (rad j) j G) (2 * (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 G)) ∧
        ∀ Z ⊆ s21BinUniverse p.d b.1, (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) →
          ∀ j ∈ Z, ∫ u, (X ε e b).Fz Z (j + rad j • u) ∂(unitSphereProb p.d) = 0) ∧
      -- outside the exceptional set the competitor satisfies its Weyl identity
      (∀ g, id g ∉ (X ε e b).N → ∀ f : C(Space p.d, ℝ), ∀ x y, Dcomp (addFun g f) (x, y) =
        (Dcomp g).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y)) ∧
      -- SV-21.10–.13's lower-count inputs on the full bin data (R1′), except (13.38), with the
      -- thin-shell contracts (R3c), and the base field's lower crossings (R5)
      (∀ g (V V' : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b.1 → V' ⊆ V →
        T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b.1 V →
          (∀ j ∈ V', Sel ε e b g j) → id g ∉ (X ε e b).N →
        (∀ I ⊆ V', I.Nonempty → (∃ c, ∀ x ∈ I, (X ε e b).col x = c) →
          T21R5cSubsetRest' (X ε e b) ((2 : ℝ)⁻¹ ^ b.1.1) cR εA qR Hr ε₀ c₁ b₀ (Rs b) g I) ∧
        ∀ j ∈ V', ∃ A, (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 g ≤ A ∧
          ∀ x y : Space p.d, cubicalRadius (x - j) ≤ ρ₁ * radC b j →
            ρ₂ * radC b j ≤ cubicalRadius (y - j) →
            ENNReal.ofReal (aG * A) ≤ (Ecan g).toExtMetric (x, y))

open Classical in
/-- **`T21R5R4FSteps` from the member-indexed field inputs** (copy of
`t21r5r4_steps_of_fieldInputsN`, `S21/T21R5R4Steps.lean:284`): SV-21.14 by `t21r5r4_shiftAt_of_rest`
at the fields where a capped output exists (`T21R5cShiftRestCap` gives `T21R5cShiftRest'` there); the
insertion clause on the certified subset `V'`; the outputs' cap at the base field from the bin
data's cap (`t21r5r4f_setDist_weighted_le`); then `t21r5r4f_steps_of_fieldOutputs`. -/
theorem t21r5r4f_steps_of_fieldInputsN (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ) {nF : ℕ}
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → Distribution p.d →
      Space p.d → Prop)
    (hθ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2)
    (hEs : Strong p Ecan) (hV₁K : V₁ ⊆ cappedConstraint 0 1) (hV₂K : V₂ ⊆ cappedConstraint 0 1)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (h : T21R5R4FFieldInputsN p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work
      Jf εS nF Sel) :
    T21R5R4FSteps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS
      nF := by
  obtain ⟨X, L, c₁, b₀, cR, qR, Hr, AV, gain, ε₀, εA, aG, aD, ρ₁, ρ₂, Rs, radC, Rinf, hC, hc₁,
    hc₁C, hc, hcC, hqR, hHr, hb₀, hL, hgain, hA, hAV, hε₀0, hε₀, hεA, hqRe, haG, haD, hEv, hF,
    hsel, hrange⟩ := h
  have hden : 0 < 1 + (1 - qR) * Hr := by nlinarith
  set κo := C * gain / (4 * (1 + (1 - qR) * Hr)) with hκo
  have hκo0 : 0 < κo := by positivity
  have hκo1 : κo ≤ 1 := by
    rw [hκo, div_le_one (by positivity)]
    linarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hweyl := hEs.2.1.weyl (normLGFLaw p.d) id hplus
  have hconv : ∀ᵐ g ∂normLGFLaw p.d, id g ∈ convSet p.d :=
    hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 one_pos 0
  apply t21r5r4f_steps_of_fieldOutputs p Ecan Dcomp W₁ W₂ V₁ V₂ U₁ U₂ Work Jf Sel hθ
  have hκL : κo / L ≤ 1 := (div_le_one hLpos).mpr (by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith)
  refine ⟨X, L, 1, C, c₁, b₀, κo, cR, εA, qR, Hr, AV, κo / L, ρ₁, ρ₂, aD, Rs, radC, Rinf, hc₁,
    hc₁C, hc, hcC, hqR, hHr, hb₀, hκo0, hκo1, div_pos hκo0 hLpos, hκL, hAV, hεA, hqRe, hEv, hF,
    hsel, ?_⟩
  intro ε hε e he b hb
  obtain ⟨hDm, hEm, hK, hK₁, hK₂, hSf, hδ, hgX, hDz, hf, hsuppR, hRK, hRdisj, hcol, herror,
    herror4, hξ, hfc, hFz, hRsh, hRinf, hwork, hsupp, hend, hwt, hrest, hNnull, hmean,
    ⟨rad, hrad, hsf, hmeanL⟩, hweylD, hsubI⟩ := hrange ε hε e he b hb
  have hgain' : 0 < (X ε e b).gain := by rw [hgX]; exact hgain
  have hElsc : ∀ G, LowerSemicontinuous
      (fun xy : Space p.d × Space p.d => (X ε e b).Em G xy) := fun G => by
    rw [hEm G]; exact (Ecan G).lowerSemicontinuous
  have hconvL : ∀ᵐ g ∂normLGFLaw p.d, ∀ j ∈ s21BinUniverse p.d b.1,
      ∃ a, Tendsto (sphereAvgSeq (id g) (rad j) j) atTop (nhds a) :=
    (Filter.eventually_all_finset _).2 fun j hj =>
      hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 (hrad j hj) j
  have hq : (0 : ℝ) < (2 : ℝ)⁻¹ ^ b.1.1 := by positivity
  have hsf' : ∀ j G, (X ε e b).sf j G =
      min (s21Unit p (rad j) j G) (2 * (2 : ℝ)⁻¹ ^ b.1.1 * (X ε e b).Sf G) := fun j G => by
    rw [hsf j G, hSf G]
  -- SV-21.14's rule-level clauses
  have hae : ∀ᵐ h ∂normLGFLaw p.d, (∃ Z ⊆ s21BinUniverse p.d b.1, Z.Nonempty ∧
      addFun h ((X ε e b).Fz Z) ∈ (X ε e b).eventCap C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1)
        (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD AH Z) →
      T21R5R4ShiftAt (X ε e b) C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1) (C * gain / (4 * (1 + (1 - qR) * Hr)))
        cR εA qR Hr AV (Rs b) (radC b) ρ₁ ρ₂ aD (s21BinUniverse p.d b.1) h := by
    filter_upwards [hrest, hcomp, hweyl, hconv, hconvL] with h h1 h2 h3 h4 h5 hex
    exact t21r5r4_shiftAt_of_rest p Ecan Dcomp (X ε e b) _ h hDm hEm hDz hSf hξ hfc hFz hmean hq
      rad hrad hsf' hmeanL ⟨h1.1, h1.2.1, fun _ => h1.2.2 hex⟩ h2 h3 h4 h5
  -- avoidance of the exceptional set, from its nullity (`map_shiftNorm_ac`)
  have hav : ∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b.1).powersetCard m,
      addFun (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N ∧
        shiftNorm (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N := by
    intro m
    obtain ⟨M, -, hMb⟩ := hF m
    rw [eventually_all_finset]
    intro Z hZ
    obtain ⟨hZU, hZm⟩ := Finset.mem_powersetCard.mp hZ
    filter_upwards [t21r5c_avoid_of_null hd2 (normLGFLaw p.d) hnorm hNnull ((X ε e b).Fz Z)
      (hMb ε e b Z hZm.le)] with g hg
    refine ⟨?_, hg⟩
    rwa [t21r5c_shiftNorm_eq_addFun _ _ (hmean Z hZU)] at hg
  -- pinning invariance: the pinned shift is the plain shift
  have hinv : ∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b.1).powersetCard m,
      (shiftNorm (id g) ((X ε e b).Fz Z) ∈ (X ε e b).eventCap C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD AH Z ↔
        addFun (id g) ((X ε e b).Fz Z) ∈ (X ε e b).eventCap C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD AH Z) :=
    fun m => Filter.Eventually.of_forall fun g Z hZ => by
      rw [t21r5c_shiftNorm_eq_addFun _ _ (hmean Z (Finset.mem_powersetCard.mp hZ).1)]
  refine ⟨hf, hsuppR, hRK, hRdisj, hcol, hgain'.le, herror, hElsc, hRsh, hRinf, hwork, hsupp,
    hend, hae, hav, hinv, ?_⟩
  intro k hk1 g V V' hVU hV'V _ hbin hselV hN I hI
  obtain ⟨hsubR', hcross⟩ := hsubI g V V' hVU hV'V hbin hselV hN
  have hVU' : V' ⊆ s21BinUniverse p.d b.1 := hV'V.trans hVU
  have hKc : IsCompact (X ε e b).K := by rw [hK]; exact isCompact_cappedConstraint _ _
  have hK₁K : ∀ G, (X ε e b).K₁f G ⊆ (X ε e b).K := fun G x hx => by
    rw [hK₁] at hx
    rw [hK]
    exact hV₁K hx.1
  have hK₂K : ∀ G, (X ε e b).K₂f G ⊆ (X ε e b).K := fun G x hx => by
    rw [hK₂] at hx
    rw [hK]
    exact hV₂K hx.1
  have hSpos : ∀ G, 0 < (X ε e b).Sf G := fun G => by
    rw [hSf]
    simp only [s21Unit, abs_one, Real.one_rpow, one_mul]
    exact Real.exp_pos _
  have hRdisjI : ∀ I' ⊆ V', (∃ c, ∀ x ∈ I', (X ε e b).col x = c) →
      (↑I' : Set (Space p.d)).PairwiseDisjoint (X ε e b).R := fun I' hIV ⟨c, hc⟩ =>
    (hRdisj c).subset fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hVU' (hIV (Finset.mem_coe.mp hx)), hc x (Finset.mem_coe.mp hx)⟩)
  -- (13.38) at the base field: the (13.25) conjunct of the full bin data
  have h1338 : ENNReal.ofReal (C * (s21SetDist ((X ε e b).Dm g) (X ε e b).K ((X ε e b).K₁f g)
      ((X ε e b).K₂f g)).toReal - (X ε e b).δ * (X ε e b).Sf g) ≤
      s21SetDist ((X ε e b).Em g) (X ε e b).K ((X ε e b).K₁f g) ((X ε e b).K₂f g) := by
    rw [hDm, hEm, hK, hK₁, hK₂, hSf, hδ]
    exact hbin.2.2.1
  -- the discount weights and the discounted competitors (Weyl for `Dcomp` at `g ∉ N`)
  have hwOf : Continuous ((X ε e b).Dm g).val → ∀ J,
      Continuous (s21DiscountWeight (X ε e b).ξ (X ε e b).f J ∘ ((X ε e b).Dm g).val) :=
    fun hval J => (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_finsetSum _ fun i _ => hfc i)).neg)).comp hval
  have hDzw : ∀ (hval : Continuous ((X ε e b).Dm g).val) Z, (X ε e b).Dz Z g =
      ((X ε e b).Dm g).weighted (s21DiscountWeight (X ε e b).ξ (X ε e b).f Z) (hwOf hval Z)
        (fun _ => Real.exp_pos _) := by
    intro hval Z
    refine ExtMetric.ext fun pr => ?_
    change ((X ε e b).Dz Z g).dist pr =
      ((X ε e b).Dm g).weightedDistOn (s21DiscountWeight (X ε e b).ξ (X ε e b).f Z) univ pr
    have hwf : s21DiscountWeight (X ε e b).ξ (X ε e b).f Z =
        fun z => Real.exp (p.ξ.1 * (-((X ε e b).Fz Z)) z) :=
      funext fun z => by
        simp only [s21DiscountWeight, hξ, ContinuousMap.neg_apply, hFz, mul_neg]
    rw [hwf, hDz, hDm]
    obtain ⟨x, y⟩ := pr
    exact hweylD g hN (-((X ε e b).Fz Z)) x y
  -- the labels of `V'` have nonempty supports (`T21R5cSubsetRest'` at `{j}`: the gain)
  have hsuppV : ∀ j ∈ V', (s21BSupp (X ε e b).f j).Nonempty := fun j hj => by
    obtain ⟨hval, hrest'⟩ := hsubR' {j} (Finset.singleton_subset_iff.mpr hj)
      (Finset.singleton_nonempty j)
      ⟨(X ε e b).col j, fun x hx => by rw [Finset.mem_singleton.mp hx]⟩
    obtain ⟨-, -, -, hgainI, -⟩ := hrest' (hwOf hval)
    exact t21r5r4_supp_nonempty hf hgain' hq (hSpos g) j hgainI
  -- every profile of a monochromatic subset vanishes on each label's hollow band
  have hzero : ∀ I' ⊆ V', (∃ c, ∀ x ∈ I', (X ε e b).col x = c) → ∀ Z ⊆ I', ∀ j ∈ Z,
      (s21BSupp (X ε e b).f j).Nonempty → ∀ x, Rs b j 0 ≤ linfDist j x →
      linfDist j x < Rinf b j → ∀ i ∈ Z, (X ε e b).f i x = 0 :=
    fun I' hIV hmono Z hZ j hj hne x hx0 hx1 =>
      t21r5r4_zero_on_band hf hsuppR ((hRdisjI I' hIV hmono).subset (Finset.coe_subset.mpr hZ))
        hj (hwork j (hVU' (hIV (hZ hj))) hne x hx0 hx1) (hsupp j (hVU' (hIV (hZ hj)))) hx0
  have hsg : ∀ j ∈ V', 0 < (X ε e b).sf j g := fun j hj => by
    rw [hsf']
    exact lt_min (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hrad j (hVU' hj)).ne') _)
      (Real.exp_pos _)) (mul_pos (mul_pos two_pos hq) (hSpos g))
  -- the contracts at `D_{g−f_Z}` (the coincidence)
  have hshellZ : ∀ Z ⊆ V', (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) → ∀ j ∈ Z,
      S21BShellContract ((X ε e b).Dz Z g) ((X ε e b).Em g) j (Rs b j) εA ((X ε e b).sf j g) qR
        Hr := by
    intro Z hZV hmono j hj
    obtain ⟨hval, hrest'⟩ := hsubR' Z hZV ⟨j, hj⟩ hmono
    have hcon := (hrest' (hwOf hval)).2.2.2.2.2.1 j hj
    have hjU : j ∈ s21BinUniverse p.d b.1 := hVU' (hZV hj)
    rw [hDzw hval Z]
    refine t21r5r4_shellContract_weighted (hwOf hval Z) (fun _ => Real.exp_pos _)
      (hRsh j hjU).monotone (hRinf j hjU) (fun x hx0 hx1 => ?_) hcon
    have hz := hzero Z hZV hmono Z subset_rfl j hj (hsuppV j (hZV hj)) x hx0 hx1
    simp only [s21DiscountWeight, Finset.sum_eq_zero hz, mul_zero, neg_zero, Real.exp_zero]
  -- the own-region charges at `D_{g−f_Z}` (the lower crossings, `E ≤ C D`, one profile's discount)
  have hchargeZ : ∀ Z ⊆ V', (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) → ∀ j ∈ Z,
      S21BOwnCharge ((X ε e b).Dz Z g) j (radC b j) ρ₁ ρ₂
        (aD * (2 : ℝ)⁻¹ ^ b.1.1 * (X ε e b).Sf g) ((X ε e b).R j) := by
    intro Z hZV hmono j hj
    obtain ⟨hval, -⟩ := hsubR' Z hZV ⟨j, hj⟩ hmono
    obtain ⟨A, hqA, hcrossj⟩ := hcross j (hZV hj)
    rw [hDzw hval Z]
    refine t21r5r4_ownCharge_of_lower (E := (X ε e b).Em g) (hwOf hval Z)
      (fun _ => Real.exp_pos _) (m := aD * C / aG) (A := aG * A)
      (div_pos (mul_pos haD hC) haG) hC (fun x => ?_) (fun x y => ?_) ((X ε e b).R j)
      (fun x y hx hy => ?_) ?_
    · obtain ⟨i, -, hsum⟩ :=
        t21r5r4_sum_eq_single hf hsuppR (hRdisjI Z hZV hmono) ⟨j, hj⟩ x
      rw [div_le_iff₀ haG]
      show aD * C ≤ Real.exp (-((X ε e b).ξ * ∑ l ∈ Z, (X ε e b).f l x)) * aG
      rw [hsum]
      exact hwt i x
    · rw [hEm, hDm]; exact hbin.1 x y
    · rw [hEm]; exact hcrossj x y hx hy
    · rw [hSf]
      have e1 : aD * C / aG * (aG * A) = aD * C * A := by field_simp
      rw [e1]
      calc aD * (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 g * C
          = aD * C * ((2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 g) := by ring
        _ ≤ aD * C * A := mul_le_mul_of_nonneg_left hqA (mul_pos haD hC).le
  have hins := t21r5r4_insertion_of_subsets (X ε e b) (Rsh := Rs b) (radC := radC b)
    (εA := εA) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (aD := aD) hC hc hcC hqR hHr hgain' (hgX ▸ hA) hq L hL g V'
    (fun i hi => hcol i (hVU' hi))
    (fun I' hIV hne hmono => t21r5c_subsetInputs_of_rest p Ecan Dcomp (X ε e b) g I' hDm hEm
      hDz hξ hfc hFz hf hq rad (fun j hj => hrad j (hVU' (hIV hj))) hsf' hbin.1 (hweylD g hN)
      hKc (hK₁K g) (hK₂K g) hε₀0 (hgX ▸ hε₀) (hSpos g) (hgX ▸ herror4)
      (hRdisjI I' hIV hmono) (fun j hj => hRK j (hVU' (hIV hj)))
      (t21r5r4_subsetRest_of_subsetRest' (X ε e b) (Rinf := Rinf b) (hElsc g)
        (fun j hj => hsg j (hIV hj)) hεA hc hqRe hHr (fun j hj => hRsh j (hVU' (hIV hj)))
        (fun j hj => hRinf j (hVU' (hIV hj))) (fun j hj => hwork j (hVU' (hIV hj)))
        (fun j hj => hsupp j (hVU' (hIV hj))) (fun j hj => hend g j (hVU' (hIV hj)))
        (hzero I' hIV hmono) (hsubR' I' hIV hne hmono)))
    h1338 hshellZ hchargeZ k hk1 I hI
  rw [hgX] at hins
  obtain ⟨Z, hZI, hZc, hZev⟩ := hins
  refine ⟨Z, hZI, hZc, hZev, ?_⟩
  -- R5′'s cap at the base field: discounting only shortens, and the bin data's cap
  obtain ⟨hIV', hIk⟩ := Finset.mem_powersetCard.mp hI
  obtain ⟨j₀, hj₀⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hval, -⟩ := hsubR' {j₀} (Finset.singleton_subset_iff.mpr (hIV' hj₀))
    (Finset.singleton_nonempty j₀)
    ⟨(X ε e b).col j₀, fun x hx => by rw [Finset.mem_singleton.mp hx]⟩
  have hw1 : ∀ x, s21DiscountWeight (X ε e b).ξ (X ε e b).f Z x ≤ 1 :=
    s21DiscountWeight_le_one (by rw [hξ]; exact p.ξ.2.le) hf Z
  have hle := t21r5r4f_setDist_weighted_le ((X ε e b).Dm g) _ (hwOf hval Z)
    (fun _ => Real.exp_pos _) hw1 (hK₁K g) (hK₂K g)
  rw [← hDzw hval Z] at hle
  show s21SetDist ((X ε e b).Dz Z g) (X ε e b).K ((X ε e b).K₁f g) ((X ε e b).K₂f g) ≤
    ENNReal.ofReal (AH * (X ε e b).Sf g)
  refine hle.trans ?_
  rw [hDm, hK, hK₁, hK₂, hSf]
  exact hbin.2.1

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4f_setDist_weighted_le
#print axioms PositiveQMetric.t21r5r4f_pigeonhole
#print axioms PositiveQMetric.t21r5r4f_steps_of_fieldOutputs
#print axioms PositiveQMetric.t21r5r4f_steps_of_fieldInputsN
