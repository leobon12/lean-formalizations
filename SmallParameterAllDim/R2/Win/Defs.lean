import HigherDimLQGContinuity.Core.Interfaces
import HigherDimLQGContinuity.Param.Interval

/-!
# Small parameter windows: the library statements restricted to `(0, ξ₀]` (packet RB-WIN, route R2)

HigherDimLQGContinuity (HDLC) states Lemma 2.1 (`UniformEstimates d ξ̄ s`), Proposition 3.7 (`Prop37Shape d`) and the
continuous version (`PosVersionStmt d X`) on the whole positive subcritical set. At `d = 2` the planar uniform estimates
(packets RB-FAT2, RB-UE2) hold only on a small window `ξ̄ ≤ ξ₀`, and F needs only small parameters (`γ ↓ 0`). This file
defines the window-restricted statements and the coercions from the full ones:

* `Prop37At d ξ̄` — the body of `Prop37Shape d` at one window end `ξ̄` (so `Prop37Shape d` is
  `∀ ξ̄, 0 < ξ̄ → √(2d) < Q(ξ̄) → Prop37At d ξ̄`, by `Iff.rfl`: `prop37Shape_iff`);
* `UniformEstimatesSmall d ξ₀ s` — `UniformEstimates d ξ̄ s` for every subcritical `ξ̄ ≤ ξ₀`;
* `Prop37ShapeSmall d ξ₀` — `Prop37At d ξ̄` for every subcritical `ξ̄ ∈ (0, ξ₀]`;
* `winSet d ξ₀ = {ξ | 0 < ξ ∧ ξ < ξ₀ ∧ √(2d) < Q(ξ)}` and `PosVersionStmtSmall d ξ₀ X` — `PosVersionStmt d X` with the
  version property and the almost-sure continuity required only on `winSet d ξ₀`.

Coercions: `uniformEstimatesSmall_of_forall`, `prop37ShapeSmall_of_prop37Shape`, `posVersionStmtSmall_of_posVersionStmt`
(full → small), the `_mono` lemmas (shrinking `ξ₀`), `uniformEstimates_mono` (HDLC's structure is antitone in the window),
`uniformEstimatesSmall_iff` (at a subcritical `ξ₀` the small family is exactly HDLC's structure at `ξ₀`),
`prop37Shape_iff_forall_small`, `winSet_eq_Ioo`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.R2.Win

open MeasureTheory Set
open scoped ENNReal
open HigherDimLQGContinuity HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-! ### Proposition 3.7 at one window end -/

/-- The body of HDLC's `Prop37Shape d` at the window end `ξ̄` (verbatim). -/
def Prop37At (d : ℕ) (ξbar : ℝ) : Prop :=
  ∃ ps c' : ℝ, 0 < ps ∧ ps < 1 ∧ 0 < c' ∧ ∀ R : ℝ, 1 ≤ R →
    ∃ B M C c : ℝ, 0 < B ∧ 0 < M ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
      ∀ a ∈ Ioc (0 : ℝ) ξbar, ∀ ξ ∈ Icc a ξbar, ∀ η ∈ Icc a ξbar, ∀ D E : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D → IsStrongExpMetric d η (distExp d η) E →
        ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → ∀ n : ℝ,
          C * δ ^ (-M) * Real.log (C / δ) ≤ n → |ξ - η| * n ≤ c * δ →
          (|ξ - η| ≤ Real.exp (-(C * a ^ (-B) * δ ^ (-B))) ∨
            pinLaw d 10 {g | ENNReal.ofReal (c' * δ) < supDistLU d 1 (rho D g).1 (rho E g).1} ≤
              ENNReal.ofReal ps) →
          normLGFLaw d {g | ENNReal.ofReal δ <
              supDistLU d R (logProfile (rho D g).1) (logProfile (rho E g).1)} ≤
            ENNReal.ofReal (C * δ ^ (-M) * Real.exp (-(c * δ ^ M * n)))

/-- `Prop37Shape d` is `Prop37At d ξ̄` at every positive subcritical `ξ̄` (definitional). -/
theorem prop37Shape_iff (d : ℕ) :
    Prop37Shape d ↔ ∀ ξbar : ℝ, 0 < ξbar → Real.sqrt (2 * d) < distExp d ξbar → Prop37At d ξbar :=
  Iff.rfl

/-! ### The small-window statements -/

/-- **Lemma 2.1 on a small window** (`UniformEstimatesSmall d ξ₀ s`): HDLC's `UniformEstimates d ξ̄ s` for every
positive subcritical `ξ̄ ≤ ξ₀`. At a subcritical `ξ₀` this is exactly `UniformEstimates d ξ₀ s`
(`uniformEstimatesSmall_iff`). -/
def UniformEstimatesSmall (d : ℕ) (ξ₀ s : ℝ) : Prop :=
  ∀ ξbar ∈ subcritSet d, ξbar ≤ ξ₀ → UniformEstimates d ξbar s

/-- **Proposition 3.7 on a small window** (`Prop37ShapeSmall d ξ₀`): HDLC's `Prop37Shape d` restricted to window ends
`ξ̄ ∈ (0, ξ₀]`. -/
def Prop37ShapeSmall (d : ℕ) (ξ₀ : ℝ) : Prop :=
  ∀ ξbar : ℝ, 0 < ξbar → ξbar ≤ ξ₀ → Real.sqrt (2 * d) < distExp d ξbar → Prop37At d ξbar

/-- The positive subcritical parameters below `ξ₀`. -/
def winSet (d : ℕ) (ξ₀ : ℝ) : Set ℝ :=
  {ξ : ℝ | 0 < ξ ∧ ξ < ξ₀ ∧ Real.sqrt (2 * d) < distExp d ξ}

/-- **The continuous version on a small window** (`PosVersionStmtSmall d ξ₀ X`): HDLC's `PosVersionStmt d X` with the
version property and the almost-sure continuity required only on `winSet d ξ₀ = (0, ξ₀) ∩ subcritSet d`. -/
def PosVersionStmtSmall (d : ℕ) (ξ₀ : ℝ) (X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)) : Prop :=
  Measurable (Function.uncurry X) ∧
  (∀ ξ : ℝ, 0 < ξ → ξ < ξ₀ → Real.sqrt (2 * d) < distExp d ξ → ∀ D : DistRd d → ContMetric d,
    IsStrongExpMetric d ξ (distExp d ξ) D → ∀ᵐ g ∂(normLGFLaw d), X ξ g = (rho D g).1) ∧
  ∀ᵐ g ∂(normLGFLaw d), ContinuousOn (fun ξ => X ξ g) (winSet d ξ₀)

/-! ### Basic facts -/

theorem winSet_subset_subcritSet (d : ℕ) (ξ₀ : ℝ) : winSet d ξ₀ ⊆ subcritSet d :=
  fun _ h => ⟨h.1, h.2.2⟩

theorem winSet_mono (d : ℕ) {ξ₀ ξ₁ : ℝ} (h : ξ₁ ≤ ξ₀) : winSet d ξ₁ ⊆ winSet d ξ₀ :=
  fun _ hξ => ⟨hξ.1, hξ.2.1.trans_le h, hξ.2.2⟩

/-- `winSet d ξ₀ = (0, min ξ₀ ξ_c)`. -/
theorem winSet_eq_Ioo {d : ℕ} (hd : 2 ≤ d) (ξ₀ : ℝ) : winSet d ξ₀ = Ioo 0 (min ξ₀ (xiCrit d)) := by
  ext ξ
  have h := Set.ext_iff.1 (subcritSet_eq_Ioo hd) ξ
  simp only [winSet, subcritSet, mem_ofPred_eq, mem_Ioo, lt_min_iff] at h ⊢
  constructor
  · rintro ⟨h0, hlt, hs⟩
    exact ⟨h0, hlt, (h.1 ⟨h0, hs⟩).2⟩
  · rintro ⟨h0, hlt, hc⟩
    exact ⟨h0, hlt, (h.2 ⟨h0, hc⟩).2⟩

theorem isOpen_winSet {d : ℕ} (hd : 2 ≤ d) (ξ₀ : ℝ) : IsOpen (winSet d ξ₀) := by
  rw [winSet_eq_Ioo hd]
  exact isOpen_Ioo

/-- HDLC's `UniformEstimates` is antitone in the window end. -/
theorem uniformEstimates_mono {d : ℕ} {ξ₀ ξ₁ s : ℝ} (h : ξ₁ ≤ ξ₀) (hU : UniformEstimates d ξ₀ s) :
    UniformEstimates d ξ₁ s := by
  have hI : Ioc (0 : ℝ) ξ₁ ⊆ Ioc 0 ξ₀ := Ioc_subset_Ioc_right h
  refine ⟨fun ξ hξ => hU.logIntegrable ξ (hI hξ), ?_, ?_, ?_, ?_, ?_, fun ξ hξ => hU.proper ξ (hI hξ)⟩
  · obtain ⟨p, σ, β, C, A, hp, hσ, hσ1, hβ, hC, hA, H⟩ := hU.envelope
    exact ⟨p, σ, β, C, A, hp, hσ, hσ1, hβ, hC, hA, fun ξ hξ => H ξ (hI hξ)⟩
  · intro z r₁ r₂ q h1 h12 hq
    obtain ⟨K, hK⟩ := hU.cross z r₁ r₂ q h1 h12 hq
    exact ⟨K, fun ξ hξ => hK ξ (hI hξ)⟩
  · obtain ⟨pp, hpp, H⟩ := hU.diam
    refine ⟨pp, hpp, fun U Kc hU' hb hc hK hKU => ?_⟩
    obtain ⟨K, hK⟩ := H U Kc hU' hb hc hK hKU
    exact ⟨K, fun ξ hξ => hK ξ (hI hξ)⟩
  · intro x y hxy q hq
    obtain ⟨K, hK⟩ := hU.logMoments x y hxy q hq
    exact ⟨K, fun ξ hξ => hK ξ (hI hξ)⟩
  · obtain ⟨pe, hpe, H⟩ := hU.escape
    refine ⟨pe, hpe, fun K hK => ?_⟩
    obtain ⟨CK, hCK⟩ := H K hK
    exact ⟨CK, fun ξ hξ => hCK ξ (hI hξ)⟩

/-- HDLC's structure at one window end gives the small family. -/
theorem uniformEstimatesSmall_of_uniformEstimates {d : ℕ} {ξ₀ s : ℝ} (hU : UniformEstimates d ξ₀ s) :
    UniformEstimatesSmall d ξ₀ s :=
  fun _ _ h => uniformEstimates_mono h hU

/-- At a subcritical `ξ₀` the small family is exactly HDLC's structure at `ξ₀`. -/
theorem uniformEstimatesSmall_iff {d : ℕ} {ξ₀ s : ℝ} (h₀ : ξ₀ ∈ subcritSet d) :
    UniformEstimatesSmall d ξ₀ s ↔ UniformEstimates d ξ₀ s :=
  ⟨fun hU => hU ξ₀ h₀ le_rfl, uniformEstimatesSmall_of_uniformEstimates⟩

/-! ### Coercions: full → small, and shrinking the window -/

theorem uniformEstimatesSmall_of_forall {d : ℕ}
    (hU : ∀ ξbar ∈ subcritSet d, ∀ s ∈ Icc (1 : ℝ) 10, UniformEstimates d ξbar s) (ξ₀ : ℝ) :
    ∀ s ∈ Icc (1 : ℝ) 10, UniformEstimatesSmall d ξ₀ s :=
  fun s hs ξbar hbar _ => hU ξbar hbar s hs

theorem uniformEstimatesSmall_mono {d : ℕ} {ξ₀ ξ₁ s : ℝ} (h : ξ₁ ≤ ξ₀) (hU : UniformEstimatesSmall d ξ₀ s) :
    UniformEstimatesSmall d ξ₁ s :=
  fun ξbar hbar hle => hU ξbar hbar (hle.trans h)

theorem prop37ShapeSmall_of_prop37Shape {d : ℕ} (hP : Prop37Shape d) (ξ₀ : ℝ) : Prop37ShapeSmall d ξ₀ :=
  fun ξbar h0 _ hsub => hP ξbar h0 hsub

theorem prop37ShapeSmall_mono {d : ℕ} {ξ₀ ξ₁ : ℝ} (h : ξ₁ ≤ ξ₀) (hP : Prop37ShapeSmall d ξ₀) :
    Prop37ShapeSmall d ξ₁ :=
  fun ξbar h0 hle hsub => hP ξbar h0 (hle.trans h) hsub

/-- `Prop37Shape d` is the conjunction of all its small-window restrictions. -/
theorem prop37Shape_iff_forall_small (d : ℕ) : Prop37Shape d ↔ ∀ ξ₀ : ℝ, Prop37ShapeSmall d ξ₀ :=
  ⟨prop37ShapeSmall_of_prop37Shape, fun h ξbar h0 hsub => h ξbar ξbar h0 le_rfl hsub⟩

theorem posVersionStmtSmall_of_posVersionStmt {d : ℕ} {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)}
    (hX : PosVersionStmt d X) (ξ₀ : ℝ) : PosVersionStmtSmall d ξ₀ X :=
  ⟨hX.1, fun ξ h0 _ hsub D hD => hX.2.1 ξ h0 hsub D hD,
    hX.2.2.mono fun _ hg => hg.mono (winSet_subset_subcritSet d ξ₀)⟩

theorem posVersionStmtSmall_mono {d : ℕ} {ξ₀ ξ₁ : ℝ} (h : ξ₁ ≤ ξ₀) {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)}
    (hX : PosVersionStmtSmall d ξ₀ X) : PosVersionStmtSmall d ξ₁ X :=
  ⟨hX.1, fun ξ h0 hlt hsub D hD => hX.2.1 ξ h0 (hlt.trans_le h) hsub D hD,
    hX.2.2.mono fun _ hg => hg.mono (winSet_mono d h)⟩

end SmallParameterAllDim.R2.Win
