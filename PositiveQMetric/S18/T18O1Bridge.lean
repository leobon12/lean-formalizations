import PositiveQMetric.S18.T18O1Lemma1328
import PositiveQMetric.S18.T18WorkR5

/-!
# O1-L1328, part 3: bridge to R8-F4Final's names (`S18/T18WorkR5.lean`)

The local copies of §I2 with R8-F4Final's addenda (`T18O1C5Consts` with `b_f < 1/2`, `t18o1Rescale`,
`t18o1CodeClassR`, `T18O1C5Ctr` with `hWB`, `hother`, `hbuff`) are field-for-field R8-F4Final's
`T18C5Consts`, `t18Rescale`, `t18CodeClassR`, `T18C5Ctr` (as in `S18/T18WorkR5.lean` at 10:26 CET);
the code classes agree definitionally (`t18o1_codeClassR_eq`). So O1 in R8's form, the `Prop`
`T18Lemma1328 p`, follows from the named hypothesis for every admissible pair
(`t18o1_T18Lemma1328`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- The local label constants as R8-F4Final's `T18C5Consts`. -/
def t18o1ToC5Consts (K : T18O1C5Consts) : T18C5Consts where
  a_f := K.a_f
  b_f := K.b_f
  ρc := K.ρc
  Hm := K.Hm
  αm := K.αm
  βm := K.βm
  ℓm := K.ℓm
  ℓp := K.ℓp
  a' := K.a'
  b' := K.b'
  A' := K.A'
  rI := K.rI
  rG := K.rG
  Λ' := K.Λ'
  wm := K.wm
  h_af := K.h_af
  h_band := K.h_band
  h_mod := K.h_mod
  h_clk := K.h_clk
  h_thr := K.h_thr
  h_span := K.h_span
  h_wm := K.h_wm

theorem t18o1_rescale_eq {d : ℕ} (z : Space d) (r u : ℝ) :
    t18o1Rescale z r u = t18Rescale z r u := rfl

theorem t18o1_codeClassR_eq {d : ℕ} (z : Space d) (r u ρc H α β ℓm ℓp : ℝ) :
    t18o1CodeClassR z r u ρc H α β ℓm ℓp = t18CodeClassR z r u ρc H α β ℓm ℓp := rfl

/-- **The local C5 contract is R8-F4Final's `T18C5Ctr`.** -/
theorem t18o1_ctr_toC5 {d : ℕ} {ξ : ℝ} {c : ℝ → ℝ} {K : T18O1C5Consts} {θ : T18PDc3bArmData d}
    {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)} {c₁ : ℝ}
    (h : T18O1C5Ctr ξ c K θ z r fL UL c₁) : T18C5Ctr ξ c (t18o1ToC5Consts K) θ z r fL UL c₁ where
  adm := h.adm
  armAdm := h.armAdm
  band := h.band
  hf := h.hf
  hU := h.hU
  hc1 := h.hc1
  hw := h.hw
  hsupp := h.hsupp
  hK := h.hK
  hA0 := h.hA0
  hA1 := h.hA1
  hcollar := h.hcollar
  hdisj := h.hdisj
  hEl := h.hEl
  ha := h.ha
  hb := h.hb
  hA := h.hA
  hrI := h.hrI
  hrG := h.hrG
  hWB := h.hWB
  hother := h.hother
  hbuff := h.hbuff

/-- **O1 in R8-F4Final's form** (`T18Lemma1328 p`, QAUDIT-9 §I4), CONDITIONAL on the named
hypothesis `T18O1PlacedRestorationInput` for every admissible pair, profile and constants. -/
theorem t18o1_T18Lemma1328 (p : Parameters)
    (H : ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (c₁ ARev pRev : ℝ), (0 < pRev ∧ pRev ≤ 1) →
        T18O1PlacedRestorationInput p D E c c₁ ARev pRev) :
    T18Lemma1328 p := by
  intro hQ D E hD hDpre hE hEpre c hc c₁ ARev pRev hpRev ρ hρ v hv
  obtain ⟨K, fL, UL, Θ, hctr, hsupp, hrest⟩ := t18o1_lemma1328 p hQ hD hDpre hE hEpre c hc c₁
    ARev pRev hpRev ρ hρ v hv (H hD hDpre hE hEpre c hc c₁ ARev pRev hpRev)
  exact ⟨t18o1ToC5Consts K, fL, UL, Θ, fun σ z J k => t18o1_ctr_toC5 (hctr σ z J k), hsupp, hrest⟩

end PositiveQMetric

#print axioms PositiveQMetric.t18o1_ctr_toC5
#print axioms PositiveQMetric.t18o1_T18Lemma1328
