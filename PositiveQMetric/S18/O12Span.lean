import PositiveQMetric.S18.O12SpanCore

/-!
# O12-Span: field 4's obligation O12 (`hAΛ`, `hspanS`, `hinter`)

**O12 as typed (`T18F4O12`, `S18/T18F4Obligations.lean:465`) is defective**: its binders `ρc fb`
are bound by no hypothesis, yet its conclusion `T18DiscountedSpanInputC5 … ρc fb` asks for the core's
discounted span input with weight bound `W₀ = e^{ξ fb}`. Its hypothesis (O11's span event) does not
mention `fb`. So O12 asserts the input for **every** `fb`, and then the `hAΛ` clause
`e^{ξ fb} Λw i ≤ A_i e^{ξ h_r(z)}` forces `Λw i → 0`. This file proves (`t18o12_asTyped_zeroSpan`)
that O12 as typed makes every double visit of a window by every allowed discounted output have
`D_ω`-length `0`, at every antecedent of the builder. That is false for any output that visits an open
window over a time interval: the counted outputs of Prop. 13.31 visit every positive support (4440–4442).

**The weakest correct form** (`T18F4O12R`, proved: `t18F4_o12R`) adds to O12:
* `hbud`: the span budget `e^{ξ fb} · e^{ξ fb} · K.Λ' · c(r) ≤ K.A' · c(r)` for `r > 0` (the new
  hypothesis: one `e^{ξ fb}` is `W₀`, the other converts `D_{ω−F_Z}`-length into `D_ω`-length; the
  contract's `h_span : 2Λ' ≤ A'` gives it only when `e^{2ξ fb} ≤ 2`);
* `hfb`, `hF`, `hsupp` (verbatim O13's hypotheses: `|f_i| ≤ fb`, `F = Σ f_i`, `supp f_i` inside the
  label's cube of radius `r_i`) and `hρc : 0 ≤ ρc` (O13 has `2 ≤ ρc`), which give `|F_Z| ≤ fb` on
  allowed `Z` (labels `r_i ≤ εR` apart by more than `(2 + ρc)εR`).
The builder premises are used only through the label clause `j + 1 ∈ scaleWin ε R` (`r_i ≤ εR`).
`t18o12_budget_of_const` turns `e^{2ξ fb} K.Λ' ≤ K.A'` and `c ≥ 0` into `hbud`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

section
-- the statements name every hypothesis for documentation; most names are not referenced
set_option linter.unusedVariables false

/-- The menu endpoints are distinct whenever the common path has a nondegenerate interval
`0 ≤ u < v ≤ D_ω[K](x, y)` (`D_ω[K](x, x) = 0`). -/
theorem t18o12_ne_of_length_pos (p : Parameters) (D : Rule p) {K : Set (Space p.d)} (x y : K)
    (ω : Distribution p.d) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hvL : v ≤ s18CommonLength D K x y ω) : (x : Space p.d) ≠ y := by
  intro hxy
  have hxy' : x = y := Subtype.ext hxy
  subst hxy'
  simp only [s18CommonLength, ExtMetric.internal_self, ENNReal.toReal_zero] at hvL
  linarith

/-- **`|F_Z| ≤ fb` on allowed subsets** from O13's profile hypotheses: `|f_i| ≤ fb`, `F_Z = Σ_{i∈Z} f_i`,
`tsupport f_i` inside the open cube of radius `r_i` about `z_i`, radii `≤ radM` on `S0`, and
`2 radM ≤ Hsep` (L3-Span's `t18sd_profileSum_abs_le` with `gm = 1`). -/
theorem t18o12_allowedSum_abs_le {d : ℕ} [DecidableEq (T18C4Lab d)] (S0 : Finset (T18C4Lab d))
    (f : T18C4Lab d → Space d → ℝ) (Fof : Finset (T18C4Lab d) → C(Space d, ℝ))
    {fb radM Hsep : ℝ} (hfb : ∀ i z, |f i z| ≤ fb) (hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z)
    (hsupp : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - t18c4zR i) < t18c4radR i})
    (hradM : ∀ i ∈ S0, t18c4radR i ≤ radM) (hsep : 2 * radM ≤ Hsep) :
    ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep) Z → ∀ v, |Fof Z v| ≤ fb := by
  intro Z hZ v
  rw [hFof]
  have hfb0 : 0 ≤ fb := (abs_nonneg _).trans (hfb ((0 : Space d), (0 : ℤ), (0 : ℕ)) 0)
  exact t18sd_profileSum_abs_le S0 t18c4zR t18c4radR f (gm := 1)
    (fun i _ => by simpa only [one_mul] using hsupp i) hradM zero_le_one (by linarith) hfb hfb0
    Z hZ v

/-- The budget `hbud` of `T18F4O12R` from the constant form `e^{ξ fb} e^{ξ fb} Λ' ≤ A'` and `c ≥ 0`. -/
theorem t18o12_budget_of_const {ξ fb Λ' A' : ℝ} {c : ℝ → ℝ}
    (hK : Real.exp (ξ * fb) * (Real.exp (ξ * fb) * Λ') ≤ A') (hc : ∀ r, 0 < r → 0 ≤ c r) :
    ∀ r : ℝ, 0 < r → Real.exp (ξ * fb) * (Real.exp (ξ * fb) * (Λ' * c r)) ≤ A' * c r := by
  intro r hr
  calc Real.exp (ξ * fb) * (Real.exp (ξ * fb) * (Λ' * c r))
      = Real.exp (ξ * fb) * (Real.exp (ξ * fb) * Λ') * c r := by ring
    _ ≤ A' * c r := mul_le_mul_of_nonneg_right hK (hc r hr)

/-- **O12, weakest correct form** (`T18F4O12` plus the span budget `hbud` and O13's profile
hypotheses `hfb hF hsupp`, with `0 ≤ ρc`): from O11's span event at the outputs and the C5 contract,
the core's discounted span input `T18DiscountedSpanInputC5 … ρc fb`. -/
def T18F4O12R (p : Parameters) : Prop :=
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d)) (f : T18C4Lab p.d → Space p.d → ℝ) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a ρc fb : ℝ) (hctr : ∀ z J k, T18C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1)
    -- the repair: the span budget (one `e^{ξ fb}` is `W₀`, the other the `D_{ω−F}` → `D_ω` conversion)
    (hbud : ∀ r : ℝ, 0 < r →
      Real.exp (p.ξ.1 * fb) * (Real.exp (p.ξ.1 * fb) * (K.Λ' * c r)) ≤ K.A' * c r)
    -- O13's profile hypotheses (verbatim) and `0 ≤ ρc` (O13: `2 ≤ ρc`)
    (hfb : ∀ i z, |f i z| ≤ fb) (hF : ∀ ε R e b m Z z, F ε R e b m Z z = ∑ i ∈ Z, f i z)
    (hsupp : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - t18c4zR i) < t18c4radR i})
    (hρc : 0 ≤ ρc),
    T18SurvivorSpanEventC5 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a →
    T18DiscountedSpanInputC5 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a ρc fb

/-- **O12 in its weakest correct form is proved.** At each antecedent: `x ≠ y` from `0 ≤ u < v ≤ L`;
the selector from `S18RecordSelector`; the good field from `s18GoodSet`; `D_ω[K](x, y) < ∞` from the
menu cap; `r_i ≤ εR` from the label clause of the builder premises, hence `|F_Z| ≤ fb` on allowed `Z`;
the span event at the allowed outputs from the hypothesis (O11); the per-label budget from `hbud` and
the contract's `hA : θ.A = K.A' c(r)`. Then `t18o12_coreSpanAt`. -/
theorem t18F4_o12R (p : Parameters) : T18F4O12R p := by
  intro D E _ c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M _ J θ₀ grid f F σ k θ v₀ εMax₀ Θ
    Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a ρc fb hctr hbud hfb hF hsupp hρc hS
    Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell b hb S0 hprem
  have hS' := hS Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell
    b hb S0 hprem
  have hεR : 0 < ε * R := mul_pos hε.1 hR
  have hradM : ∀ i ∈ S0, t18c4radR i ≤ ε * R := by
    intro i hi
    obtain ⟨t, -, hlab⟩ := hprem.2.2.2.2.2.2.1 i hi
    exact hlab.1.2.1.2
  have hFb := t18o12_allowedSum_abs_le S0 f (fun Z => F ε R e b Z.card Z) hfb
    (fun Z z => hF ε R e b Z.card Z z) hsupp hradM
    (show 2 * (ε * R) ≤ (2 + ρc) * (ε * R) by nlinarith)
  refine t18o12_coreSpanAt p D (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
    (t18o12_ne_of_length_pos p D _ _ ω hu huv hvL) (hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2)) ω
    hgood.1.1 (lt_of_le_of_lt hint ENNReal.ofReal_lt_top) f (fun Z => F ε R e b Z.card Z) Θ S0 c
    (Λ' := K.Λ') (q := assemblyQ b) hFb (fun Z hZ => hS' Z hZ.1) ?_
  intro i hi
  rw [show (t18c4Θ Θ i).base.A = K.A' * c (t18c4radR i) from (hctr i.1 (i.2.1 + 1) i.2.2).hA]
  exact hbud _ (t18c4radR_pos i)

/-- **What O12 as typed asserts at one antecedent, read off**: every double visit of a window by an
allowed discounted output (with the positivity premise) has `D_ω`-length `0`. Same antecedents as
`T18DiscountedSpanInputC5` (without `fb`). -/
def T18O12ZeroSpanC5 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ)
    (profL : T18C4Lab p.d → Fin J) (wm a ρc : ℝ) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
      (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
      (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
    ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
    ω ∈ s18GoodSet p D E C →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
    ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
        ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
    ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω →
    (∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ≤ 13 * R / 8) →
    ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
    ∀ S0 : Finset (T18C4Lab p.d),
    T18CoreBuilderPremC5 p D E ω R k c Θ aH K εc AHc N₀ (Work ω) G AUp ε Cw bw (r₁ * R) (N ε) (n ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v b S0 (grid ε R e b) profL
      B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) →
    ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 t18c4zR ((2 + ρc) * (ε * R))) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1,
        0 < f i (IccExtend zero_le_one (s18BasePath (Sel R e) (F ε R e b Z.card Z) ω) t)) →
      ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath (Sel R e) (F ε R e b Z.card Z) ω) τ₁ ∈
        closure (t18c4Θ Θ i).base.W →
      IccExtend zero_le_one (s18BasePath (Sel R e) (F ε R e b Z.card Z) ω) τ₂ ∈
        closure (t18c4Θ Θ i).base.W →
      (D ω).toExtMetric.len (IccExtend zero_le_one (s18BasePath (Sel R e) (F ε R e b Z.card Z) ω))
        τ₁ τ₂ = 0

/-- **The defect of O12 as typed, at the recount level.** O12 as typed, at any data with the C5
contract and O11's span event, makes every double visit of a window by every allowed discounted
output have `D_ω`-length `0` (`T18O12ZeroSpanC5`), at every antecedent of the builder: apply O12 at
every `fb` and `t18o12_len_eq_zero_of_forall_fb`. -/
theorem t18o12_asTyped_zeroSpan (p : Parameters) (H : T18F4O12 p) :
    ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d)) (f : T18C4Lab p.d → Space p.d → ℝ) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a ρc : ℝ) (hctr : ∀ z J k, T18C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1),
    T18SurvivorSpanEventC5 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a →
    T18O12ZeroSpanC5 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a ρc := by
  intro D E _ c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M _ J θ₀ grid f F σ k θ v₀ εMax₀ Θ
    Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a ρc hctr hS
    Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell b hb S0 hprem
  exact t18o12_len_eq_zero_of_forall_fb p D ω f (Sel R e) (fun Z => F ε R e b Z.card Z) Θ S0 _
    (fun fb => H D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀ εMax₀
      Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a ρc fb hctr hS Sel hSel ε hε R hR
      hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell b hb S0 hprem)

end

end PositiveQMetric

#print axioms PositiveQMetric.t18o12_ne_of_length_pos
#print axioms PositiveQMetric.t18o12_allowedSum_abs_le
#print axioms PositiveQMetric.t18o12_budget_of_const
#print axioms PositiveQMetric.t18F4_o12R
#print axioms PositiveQMetric.t18o12_asTyped_zeroSpan
