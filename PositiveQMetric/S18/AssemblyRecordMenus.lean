import PositiveQMetric.S18.AssemblyMenus
import PositiveQMetric.S18.AssemblySceneRecord

/-!
# The record's menu hypotheses from §10's core attachment input

`s18_recordMenus_of_uniformCore`: the menu data the record's consumers take — menus `Wm₁ Wm₂` at
every mesh `δ < δ₀` with `|Wm δ| ≤ Cm δ^{−K₀}` and the access failures at the two collars
(`cubicalRadius x = R`, resp. `2R`, nonsingular contact points) at most `pUp/24` — from §10's
`S18UniformCoreAttachmentInput` at each collar (`exists_uniform_contact_menus`, SV-18.3), with
`ζ = pUp/24`. The constants of the two collars are merged (`max K₀`, `max Cm`, `min δ₀`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- Menu sets at every mesh from a per-mesh existence statement. -/
theorem s18_menus_choose {d : ℕ} {δ₀ : ℝ} (Q : ℝ → Finset (Fin d → ℚ) → Prop)
    (hQ : ∀ δ ∈ Ioo 0 δ₀, ∃ V, Q δ V) :
    ∃ W : ℝ → Finset (Fin d → ℚ), ∀ δ ∈ Ioo 0 δ₀, Q δ (W δ) := by
  classical
  refine ⟨fun δ => if h : δ ∈ Ioo 0 δ₀ then Classical.choose (hQ δ h) else ∅, ?_⟩
  intro δ hδ
  simp only [dif_pos hδ]
  exact Classical.choose_spec (hQ δ hδ)

/-- `δ^{−K} ≤ δ^{−K'}` for `δ ∈ (0, 1)` and `K ≤ K'`. -/
theorem s18_rpow_neg_mono {δ K K' : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : K ≤ K') :
    δ ^ (-K) ≤ δ ^ (-K') :=
  Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le (by linarith)

/-- **The record's menu hypotheses from §10's input**, one application per collar. -/
theorem s18_recordMenus_of_uniformCore (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (nrm₁ nrm₂ : ℝ → Space p.d → Space p.d) {B : ℝ} (hB0 : 0 ≤ B)
    (hB₁ : ∀ R ω x, (cubicalRadius (x - 0) = R ∧ (i11Metric D ω).Nonsingular x) →
      cubicalRadius (nrm₁ R x) ≤ B)
    (hB₂ : ∀ R ω x, (cubicalRadius (x - 0) = 2 * R ∧ (i11Metric D ω).Nonsingular x) →
      cubicalRadius (nrm₂ R x) ≤ B)
    (hin₁ : S18UniformCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₁
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = R ∧ (i11Metric D ω).Nonsingular x) nrm₁ pt₁)
    (hin₂ : S18UniformCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₂
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = 2 * R ∧ (i11Metric D ω).Nonsingular x) nrm₂ pt₂)
    {pUp : ℝ} (hpUp : 0 < pUp) :
    ∃ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ), 0 ≤ Cm ∧ 0 < δ₀ ∧
      (∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀)) ∧
      (∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀)) ∧
      (∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
        cubicalRadius (x - 0) = R → (i11Metric D ω).Nonsingular x →
          ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
            (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
              ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24) ∧
      (∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
        cubicalRadius (x - 0) = 2 * R → (i11Metric D ω).Nonsingular x →
          ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
            (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
              ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24) := by
  have hζ : 0 < pUp / 24 := by positivity
  obtain ⟨K₁, C₁, δ₁, hC₁, hδ₁, hδ₁1, hV₁⟩ := exists_uniform_contact_menus (i11Law p)
    (fun _ ω => i11Metric D ω) U₁ (fun R ω => i11RawUnit p c R 0 ω)
    (fun R ω x => cubicalRadius (x - 0) = R ∧ (i11Metric D ω).Nonsingular x) nrm₁ pt₁ hB0 hB₁
    hin₁ hζ
  obtain ⟨K₂, C₂, δ₂, hC₂, hδ₂, hδ₂1, hV₂⟩ := exists_uniform_contact_menus (i11Law p)
    (fun _ ω => i11Metric D ω) U₂ (fun R ω => i11RawUnit p c R 0 ω)
    (fun R ω x => cubicalRadius (x - 0) = 2 * R ∧ (i11Metric D ω).Nonsingular x) nrm₂ pt₂ hB0
    hB₂ hin₂ hζ
  set δ₀ := min δ₁ δ₂ with hδ₀
  have hsub₁ : ∀ δ ∈ Ioo 0 δ₀, δ ∈ Ioo 0 δ₁ := fun δ hδ =>
    ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
  have hsub₂ : ∀ δ ∈ Ioo 0 δ₀, δ ∈ Ioo 0 δ₂ := fun δ hδ =>
    ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩
  obtain ⟨W₁, hW₁⟩ := s18_menus_choose (d := p.d) (δ₀ := δ₀) _ fun δ hδ => hV₁ δ (hsub₁ δ hδ)
  obtain ⟨W₂, hW₂⟩ := s18_menus_choose (d := p.d) (δ₀ := δ₀) _ fun δ hδ => hV₂ δ (hsub₂ δ hδ)
  refine ⟨W₁, W₂, max C₁ C₂, max K₁ K₂, δ₀, hC₁.trans (le_max_left _ _), lt_min hδ₁ hδ₂,
    ?_, ?_, ?_, ?_⟩
  · intro δ hδ
    have hδ1 : δ < 1 := lt_of_lt_of_le (hsub₁ δ hδ).2 hδ₁1.le
    calc ((W₁ δ).card : ℝ) ≤ C₁ * δ ^ (-K₁) := (hW₁ δ hδ).1
      _ ≤ max C₁ C₂ * δ ^ (-max K₁ K₂) :=
        mul_le_mul (le_max_left _ _) (s18_rpow_neg_mono hδ.1 hδ1 (le_max_left _ _))
          (Real.rpow_nonneg hδ.1.le _) (hC₁.trans (le_max_left _ _))
  · intro δ hδ
    have hδ1 : δ < 1 := lt_of_lt_of_le (hsub₂ δ hδ).2 hδ₂1.le
    calc ((W₂ δ).card : ℝ) ≤ C₂ * δ ^ (-K₂) := (hW₂ δ hδ).1
      _ ≤ max C₁ C₂ * δ ^ (-max K₁ K₂) :=
        mul_le_mul (le_max_right _ _) (s18_rpow_neg_mono hδ.1 hδ1 (le_max_right _ _))
          (Real.rpow_nonneg hδ.1.le _) (hC₂.trans (le_max_right _ _))
  · intro δ hδ R _
    have hP := (hW₁ δ hδ).2 R
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (ENNReal.toReal_le_of_le_ofReal hζ.le hP)
    intro ω hω hall
    apply hω
    intro x hxR hxN
    obtain ⟨v, hv, hx, hq, hle⟩ := hall x ⟨hxR, hxN⟩
    exact ⟨v, hv, hx, hq, hle⟩
  · intro δ hδ R _
    have hP := (hW₂ δ hδ).2 R
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (ENNReal.toReal_le_of_le_ofReal hζ.le hP)
    intro ω hω hall
    apply hω
    intro x hxR hxN
    obtain ⟨v, hv, hx, hq, hle⟩ := hall x ⟨hxR, hxN⟩
    exact ⟨v, hv, hx, hq, hle⟩

end PositiveQMetric

#print axioms PositiveQMetric.s18_recordMenus_of_uniformCore
