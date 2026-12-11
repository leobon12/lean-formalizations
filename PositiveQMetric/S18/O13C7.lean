import PositiveQMetric.S18.C7Rev3
import PositiveQMetric.S18.O13C7Builder

/-!
# O13C7 (2/2): the C7 builder field, corrected (QAUDIT-9 §K‴, `T18F4O13C7b` of `C7Rev3.lean`)

The target `T18F4O13C7b` (C7Rev3.lean:611) is the builder field at the corrected premise `t18PremC7pc`.
As typed it is not reachable from its hypotheses: four ingredients that the survivor core reads are
missing (see the report `planning/reports/O13C7.md`, findings F1–F4):

* (F1, deep visit) the core's `hvisit` needs a visit of the label centre within `rad/2 = r/4`; the premise
  stores only D3a's `T18PDc3aLabelAt`, whose visit is `< r/2` (D3a's proof, at `gOf = id`, has `< r/128`
  and weakens it);
* (F2) `hwmK : wm = K.wm` — the field's record fixes `L.wm = 2·K.wm`, the separation is typed at `wm`
  (needs `K.wm ≤ wm`) and the balls `U, Ui, buffers` at `wm·r` (need `wm ≤ K.wm`);
* (F3) `hν : 0 < ν` — the mesoscopic depth `c7Nν ε ν ≥ 1`, i.e. `t18MesoRadius ≤ R/16`, which the span
  engine `c7r_spanC7R_holds` needs (the chain's top box inside `K_{0,R}`, the geodesic's ends outside it);
* (F4) `hB₀ : 0 ≤ B₀` — `ε^{B₀}/2 ≤ q_b` (`t18pdc3c_assemblyQ_ge`), which turns `hterm` into the absorption
  of the terminal term by the label unit.

This file states the corrected field `T18F4O13C7bV` = `T18F4O13C7b` + `hν hB₀ hwmK`, with the premise
`t18PremC7pcV` = `t18PremC7pc` ∧ (V) (the deep visit), and **proves it** (`o13c7bV_holds`).

* `o13c7b_span4_site` — the `4r`-box span from (C) in site form (per-label rescaling
  `AH_i := AHc·u(r, z)/u(r, x')`, `c7r3_chainEnv_of_site`, then `o13c7b_span4` at `Ku := u(r,x')/u(r,z)`).
* `T18O13DeepVisit`, `t18PremC7pcV`, `o13c7b_field_mono`.
* `T18F4O13C7bV`, **`o13c7bV_holds`**. The geodesic's ends are `R/16`-far from the chain centre `x'`
  by the band, not by D3a: the label is visited at a central time `t` within `r/2`, so
  `11R/8 − 3r/2 < |x'| < 13R/8 + 3r/2`, while `|x| ≤ 5R/4`, `|y| ≥ 7R/4` and `r ≤ εR ≤ R/48`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The `4r`-box span from the site-form chain clause -/

/-- **The label's `4r`-box span from (C) in site form** (deterministic): a chain centre `x'` within
`r = 64^{j+1}` of the label centre `z` whose chain sum to the top is `≤ AHc·u(r, z)` (the label's own
unit), `j + 2` below the top, the top box at `x'` inside `K_{0,R}` and both ends of the geodesic
`R/16`-far from `x'`. Then any two visits of the `4r`-box at `z` are at most
`AHc·((1+εc)/εc)·u(r, z) + q^{(top − (j+2)).toNat}·L` apart. -/
theorem o13c7b_span4_site (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    {εc AHc : ℝ} (hεc : 0 < εc) (hAHc : 0 ≤ AHc) {R : ℝ} (hR : 0 < R)
    {Nm : ℕ} (hNm : 1 ≤ Nm) {ω : Distribution p.d} (hg : ω ∈ s18GoodField p D)
    (z x' : Space p.d) (j : ℤ) (hj2 : j + 2 < t18MesoLevel R Nm)
    (hzx : cubicalRadius (z - x') ≤ (64 : ℝ) ^ (j + 1))
    (hsum : o9pcChainSum p D c εc R ω x' (t18MesoLevel R Nm) (j + 1) ≤
      ENNReal.ofReal (AHc * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω))
    (hbox : ∀ w : Space p.d, cubicalRadius (w - x') ≤ t18MesoRadius R Nm →
      w ∈ cappedConstraint (0 : Space p.d) R)
    (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R)
    (hgeo : ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L)
    (hunit : HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L))
    (h0 : R / 16 < cubicalRadius ((Q 0 : Space p.d) - x'))
    (hL : R / 16 < cubicalRadius ((Q L : Space p.d) - x')) :
    ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L,
      cubicalRadius ((Q τ₁ : Space p.d) - z) ≤ 4 * (64 : ℝ) ^ (j + 1) →
      cubicalRadius ((Q τ₂ : Space p.d) - z) ≤ 4 * (64 : ℝ) ^ (j + 1) →
      τ₂ - τ₁ ≤ AHc * ((1 + εc) / εc) * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω +
        (εc / (1 + εc)) ^ (t18MesoLevel R Nm - (j + 2)).toNat * L := by
  have hp1 : (0 : ℝ) < (64 : ℝ) ^ (j + 1) := zpow_pos (by norm_num) _
  have huz0 : 0 < i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω := c7r2_unit_pos hc hp1 z ω
  have hux0 : 0 < i11RawUnit p c ((64 : ℝ) ^ (j + 1)) x' ω := c7r2_unit_pos hc hp1 x' ω
  have henv := c7r3_chainEnv_of_site p D c hux0 hsum
  have hKu : i11RawUnit p c ((64 : ℝ) ^ (j + 1)) x' ω ≤
      i11RawUnit p c ((64 : ℝ) ^ (j + 1)) x' ω / i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω *
        i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω := (div_mul_cancel₀ _ huz0.ne').ge
  have h := o13c7b_span4 p D c hc hεc (div_nonneg (mul_nonneg hAHc huz0.le) hux0.le) hR hNm hg z x'
    j hj2 hzx henv hKu hbox L Q hgeo hunit h0 hL
  have hK : AHc * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω /
      i11RawUnit p c ((64 : ℝ) ^ (j + 1)) x' ω *
      (i11RawUnit p c ((64 : ℝ) ^ (j + 1)) x' ω / i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω) = AHc := by
    field_simp
  intro τ₁ h1 τ₂ h2 hr1 hr2
  have h' := h τ₁ h1 τ₂ h2 hr1 hr2
  rw [hK] at h'
  exact h'

/-! ## §2. The corrected premise and statement -/

/-- **(V) the deep visit** at a label set: the path visits every label centre within a quarter of the
label radius, `ρ(P τ − z_i) < r_i/4` (the survivor core's `hvisit` at `rad = r/2`). D3a's proof gives
`< 64^j/2 = r_i/128` at a central time (site `= z_i`, `gOf = id`); `T18PDc3aLabelAt` records `< r_i/2`. -/
def T18O13DeepVisit (p : Parameters) (P : ℝ → Space p.d) (L : ℝ) (S0 : Finset (T18C4Lab p.d)) :
    Prop :=
  ∀ i ∈ S0, ∃ τ ∈ Icc 0 L, cubicalRadius (P τ - i.1) < t18c4radR i / 4

/-- **The corrected C7 builder premise with the deep visit**: `t18PremC7pc` ∧ (V) along the base common
path. -/
def t18PremC7pcV (p : Parameters) (D E : Rule p) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (k : ℕ) (c : ℝ → ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH aO : ℝ)
    (K : T18C7Consts) (εc AHc AHo ν mE : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (G : Set ℤ) (AUp Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (v₀ wm a : ℝ) :
    T18C7PremT p M J :=
  fun Sel ε R hR e ω u v b S0 =>
    t18PremC7pc p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν mE Work G AUp Cw bw
      r₁ n N profL v₀ wm a Sel ε R hR e ω u v b S0 ∧
    T18O13DeepVisit p
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) S0

/-- **The builder field is antitone in the premise**: a builder at `Prem` is a builder at any stronger
premise `Prem'`. -/
theorem o13c7b_field_mono {p : Parameters} {D E : Rule p} [DecidableEq (T18C4Lab p.d)]
    {c : ℝ → ℝ} {AUp ARev pRev : ℝ} {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d}
    {hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R}
    {hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R}
    {Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)} {C B₀ : ℝ} {M : ℕ} [NeZero M] {J : ℕ} {θ₀ : ℝ}
    {f : T18C4Lab p.d → Space p.d → ℝ} {U : T18C4Lab p.d → Set (Space p.d)}
    {F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)}
    {σ : ℤ} {r k : ℕ} {θ v₀ κ : ℝ}
    {θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ} {c₁ εMax₀ aD : ℝ}
    {Work : Distribution p.d → Space p.d → ℤ → Prop} {G : Set ℤ} {Lcap ρ : ℝ}
    {Ex : ℝ → ℝ → Set (Distribution p.d)} {K : T18C7Consts} {Prem Prem' : T18C7PremT p M J}
    (hPP : ∀ Sel ε R hR e ω u v b S0, Prem' Sel ε R hR e ω u v b S0 → Prem Sel ε R hR e ω u v b S0)
    (h : T18PDc3cCoreBuilderFieldC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f U
      F σ r k θ v₀ κ θb bA c₁ εMax₀ aD Work G Lcap ρ Ex K Prem) :
    T18PDc3cCoreBuilderFieldC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f U F σ
      r k θ v₀ κ θb bA c₁ εMax₀ aD Work G Lcap ρ Ex K Prem' := by
  intro Sel hSel ε hε R hR hdens ω hω hbad hgood e he hcap hnm u v hu huv hvL hband b hb S0 hP
  exact h Sel hSel ε hε R hR hdens ω hω hbad hgood e he hcap hnm u v hu huv hvL hband b hb S0
    (hPP Sel ε R hR e ω u v b S0 hP)

open Classical in
set_option linter.unusedVariables false in
/-- **O13C7, corrected and provable** (`T18F4O13C7b` of `C7Rev3.lean` with four repairs): the same
binders and hypotheses, plus `hν : 0 < ν` (depth `c7Nν ε ν ≥ 1`), `hB₀ : 0 ≤ B₀` (`ε^{B₀}/2 ≤ q_b`) and
`hwmK : wm = K.wm` (the record's `L.wm = 2·K.wm`); the conclusion is the builder field at
`t18PremC7pcV` (`t18PremC7pc` ∧ the deep visit (V)). The span input `hspanIn` stays at `t18PremC7pc`,
as `t18F4_o11C7pc` + `t18F4_o12C7A` deliver it. -/
def T18F4O13C7bV (p : Parameters) : Prop :=
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (hcpos : ∀ R, 0 < R → 0 < c R) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (hband₁ : ∀ R, 0 < R → ∀ q, cubicalRadius (pt₁ R q) ≤ 5 * R / 4) (hband₂ : ∀ R, 0 < R → ∀ q, 7 * R / 4 ≤ cubicalRadius (pt₂ R q)) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d)) (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d)) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH aO : ℝ) (K : T18C7Consts) (εc AHc AHo ν mE : ℝ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) (ρc fb bl Arest₀ inact₀ H₀ ArestL inactL : ℝ) (hεw : ∀ ε ∈ Ioo 0 εMax₀, wm * ε ≤ 1 / 16) (hε48 : ∀ ε ∈ Ioo 0 εMax₀, 48 * ε ≤ 1) (hwin : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → 2 * t18MesoRadius R (c7Nν ε ν) + 3 * (ε * R) ≤ r₁ * R / bw ^ N ε) (hεc : 0 < εc) (hAHc : 0 ≤ AHc) (hAHo : AHc * ((1 + εc) / εc) + 1 ≤ AHo) (hAHoK : AHo ≤ K.ℓp) (hν : 0 < ν) (hB₀ : 0 ≤ B₀) (hwmK : wm = K.wm) (hk : 1 ≤ k) (ha : 0 < a) (haD : aD ≤ a) (haH : a ≤ aH) (haO : a ≤ aO) (hC : 0 < C) (hθb : ∀ b, θb b = a / 2 * k * assemblyQ b) (hρc2 : 2 ≤ ρc) (hρcw : ρc ≤ wm) (hH₀ : 1 ≤ H₀) (hArest0 : 0 ≤ Arest₀) (hArestH : Arest₀ ≤ H₀) (hinact0 : 0 ≤ inact₀) (hinactH : inact₀ ≤ H₀) (hinact : inact₀ < C * (a / 2) / 16) (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)) * k) (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H₀))) (hfb : ∀ i z, |f i z| ≤ fb) (hF : ∀ ε R e b m Z z, F ε R e b m Z z = ∑ i ∈ Z, f i z) (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i}) (hUsub : ∀ i, U i ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hΘw : ∀ i w, (t18c4Θ Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w)) (hΘUi : ∀ i, (t18c4Θ Θ i).base.Ui ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hΘU : ∀ i, (t18c4Θ Θ i).base.U ⊆ U i) (hΘc1 : ∀ i, (t18c4Θ Θ i).base.c1 ≤ c₁) (hΘf : ∀ i x, (t18c4Θ Θ i).base.f x ≤ 0 → f i x ≤ 0) (hΘa : ∀ i, 0 ≤ (t18c4Θ Θ i).base.a ∧ (t18c4Θ Θ i).base.a ≤ aH * c (t18c4radR i)) (hbl : 0 ≤ bl) (hbA : ∀ b, bA b ≤ bl * assemblyQ b) (hΘb : ∀ i, bl * c (t18c4radR i) ≤ (t18c4Θ Θ i).base.b) (hΘW : ∀ i, IsOpen (t18c4Θ Θ i).base.W ∧
      (t18c4Θ Θ i).base.W ⊆ {w | cubicalRadius (w - t18c4zR i) < ρc * t18c4radR i}) (hposW : ∀ i w, 0 < f i w → w ∈ (t18c4Θ Θ i).base.W) (hΘbuf : ∀ i m, (t18c4Θ Θ i).base.buffers m ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hinactL : 0 ≤ inactL ∧ inactL ≤ inact₀) (hArestL : 0 ≤ ArestL ∧ ArestL ≤ Arest₀) (hΘrI : ∀ i, (t18c4Θ Θ i).base.rInactive ≤ ENNReal.ofReal (inactL * c (t18c4radR i))) (hΘrG : ∀ i, (t18c4Θ Θ i).base.rGeneral ≤ ENNReal.ofReal (ArestL * c (t18c4radR i))) (hterm : ∀ ε ∈ Ioo 0 εMax₀, ∀ R, 0 < R → ∀ e b, ∀ i ∈ grid ε R e b,
      (εc / (1 + εc)) ^ (t18MesoLevel R (c7Nν ε ν) - (i.2.1 + 2)).toNat *
        (AUp + 2 * s18RecEta B₀ C ε) ≤ ε ^ B₀ / 2) (hharmsIn : T18HarmsInputC7 p D c K Θ) (hspanIn : T18DiscountedSpanInputC7A p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f F σ θ
      εMax₀ Θ Work G Lcap ρ Ex ν (t18PremC7pc p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν
        mE Work G AUp Cw bw r₁ n N profL v₀ wm a)) (hWork7 : ∀ ω z j, Work ω z j → t18WorkC7 p D E c aH aO K Θ ω z j) (hctr : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1),
    T18PDc3cCoreBuilderFieldC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f U F σ
      r k θ v₀ κ θb bA c₁ εMax₀ aD Work G Lcap ρ Ex K
      (t18PremC7pcV p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν mE Work G AUp Cw bw r₁
        n N profL v₀ wm a)

/-! ## §3. The proof -/

/-- **O13C7 (corrected) is proved.** At every antecedent of `hlabCR`: the common path is a unit-speed
constrained geodesic (`t18c4_commonPath_geodesic`); at each label the `4r`-box span comes from (C) in site
form one chain level up (`o13c7b_span4_site`), with the top box at the chain centre `x'` inside `K_{0,R}`
and the ends `R/16`-far from `x'` by the band (depth `≥ 1`, `r ≤ εR ≤ R/48`); the terminal term is
absorbed by the label unit (`hterm`, the menu cap `L ≤ (AUp + 2η)·u_R(0)`, `ε^{B₀}/2 ≤ q_b ≤ u_i/u_R(0)`),
so the span is `≤ (AHc(1+εc)/εc + 1)·u_i ≤ AHo·u_i`; then the per-realization builder
`o13c7b_builder_at` with the deep visit (V), O17's occupation event and the span input. -/
theorem o13c7bV_holds (p : Parameters) : T18F4O13C7bV p := by
  intro D E _ c hcpos AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ hband₁ hband₂ Wm₁ Wm₂ C B₀ M _ J θ₀ grid f U F
    σ r k θ v₀ κ θb bA c₁ εMax₀ Θ aD Work G Lcap ρ Ex aH aO K εc AHc AHo ν mE Cw bw r₁ n N profL wm a
    ρc fb bl Arest₀ inact₀ H₀ ArestL inactL hεw hε48 hwin hεc hAHc hAHo hAHoK hν hB₀ hwmK hk ha haD
    haH haO hC hθb _hρc2 hρcw hH₀ hArest0 hArestH hinact0 hinactH hinact hr hκ hfb hF hsuppA hUsub
    hΘw hΘUi hΘU hΘc1 hΘf hΘa hbl hbA hΘb hΘW hposW hΘbuf hinactL hArestL hΘrI hΘrG hterm hharmsIn
    hspanIn _hWork7 _hctr
  subst hwmK
  intro Sel hSel ε hε R hR hdens ω hω hbadEx hgood e he hcap hnm u v hu0 huv hvL hband b hb S0 hprem
  obtain ⟨hpc, hV⟩ := hprem
  have hspanC := hspanIn Sel hSel ε hε R hR hdens ω hω hbadEx hgood e he hcap hnm u v hu0 huv hvL
    hband b hb S0 hpc
  obtain ⟨hsub, -, hNk, hN, herr, hθL, hD3a, hWS, hcertS, hsame, hsep, hunitR, hCh, -, hocc⟩ := hpc
  set x : cappedConstraint (0 : Space p.d) R := ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ with hxdef
  set y : cappedConstraint (0 : Space p.d) R := ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ with hydef
  have hx0 : cubicalRadius (x : Space p.d) ≤ 5 * R / 4 := hband₁ R hR e.1
  have hyL : 7 * R / 4 ≤ cubicalRadius (y : Space p.d) := hband₂ R hR e.2
  have hxy : (x : Space p.d) ≠ y := by
    intro hxy'
    rw [hxy'] at hx0
    linarith
  have hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤ :=
    lt_of_le_of_lt hcap ENNReal.ofReal_lt_top
  have hSelRel := fun g => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g
  obtain ⟨Q, hQP, hgeo, hunit, hcont, hQ0, hQL, -⟩ :=
    t18c4_commonPath_geodesic p D (Sel R e) x y hxy hSelRel hgood.1.1 hfin
  set L := s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω with hLdef
  set P := s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R) x y ω with hPdef
  -- scalars
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := by linarith [hε48 ε hε]
  have hNm : 1 ≤ c7Nν ε ν := by
    have hlog : 0 < Real.logb 64 ε⁻¹ :=
      Real.logb_pos (by norm_num) (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
    exact Nat.ceil_pos.mpr (mul_pos hν hlog)
  have hmesoR : t18MesoRadius R (c7Nν ε ν) ≤ R / 16 := c7r_mesoRadius_le hR hNm
  have hqb : ε ^ B₀ / 2 ≤ assemblyQ b := t18pdc3c_assemblyQ_ge hB₀ hε0 hε1 hb
  have hS0 : 0 ≤ i11RawUnit p c R 0 ω := (c7r2_unit_pos hcpos hR 0 ω).le
  have hLpos : 0 < L := by linarith
  -- the menu cap bounds the base length
  have hLle : L ≤ (AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω := by
    by_cases hMS : 0 ≤ (AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω
    · exact ENNReal.toReal_le_of_le_ofReal hMS hcap
    · exfalso
      have hz : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) = 0 := by
        have h1 := hcap
        rw [ENNReal.ofReal_of_nonpos (not_le.mp hMS).le] at h1
        exact le_antisymm h1 (by positivity)
      have hL0 : L = 0 := by
        simp only [hLdef, s18CommonLength, hz, ENNReal.toReal_zero]
      linarith
  -- the `4r`-box span at every label
  have hspan4 : ∀ i ∈ S0, ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L,
      cubicalRadius (P τ₁ - i.1) ≤ 4 * t18c4radR i →
      cubicalRadius (P τ₂ - i.1) ≤ 4 * t18c4radR i →
      τ₂ - τ₁ ≤ AHo * i11RawUnit p c (t18c4radR i) i.1 ω := by
    intro i hi τ₁ h1 τ₂ h2 hr1 hr2
    obtain ⟨hlev2, x', hx'i, hsum⟩ := hCh i hi
    obtain ⟨t, ht, hlab⟩ := hD3a i hi
    obtain ⟨⟨-, hj1, -⟩, hvis, -⟩ := hlab
    have hrad : t18c4radR i ≤ ε * R := hj1.2
    have hradpos : 0 < t18c4radR i := t18c4radR_pos i
    have hεR : ε * R ≤ R / 48 := by nlinarith [hε48 ε hε]
    have htuv : t ∈ Icc u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hb1, hb2⟩ := hband t htuv
    have hvis' : cubicalRadius (P t - i.1) < t18c4radR i / 2 := hvis
    have hx'i' : cubicalRadius (i.1 - x') ≤ t18c4radR i := hx'i
    -- where the chain centre lies
    have e1 := cubicalRadius_sub_le (P t) x' 0
    have e2 := cubicalRadius_sub_le (P t) i.1 x'
    have e3 := cubicalRadius_sub_le x' (P t) 0
    have e4 := cubicalRadius_sub_comm x' (P t)
    simp only [sub_zero] at e1 e3
    have hx'lo : 11 * R / 8 - 3 * t18c4radR i / 2 < cubicalRadius x' := by linarith
    have hx'hi : cubicalRadius x' < 13 * R / 8 + 3 * t18c4radR i / 2 := by linarith
    -- the geodesic's ends are `R/16`-far from the chain centre (by the band)
    have f1 := cubicalRadius_sub_le x' (x : Space p.d) 0
    have f2 := cubicalRadius_sub_comm (x : Space p.d) x'
    simp only [sub_zero] at f1
    have h0 : R / 16 < cubicalRadius ((Q 0 : Space p.d) - x') := by rw [hQ0]; linarith
    have g1 := cubicalRadius_sub_le (y : Space p.d) x' 0
    simp only [sub_zero] at g1
    have hL : R / 16 < cubicalRadius ((Q L : Space p.d) - x') := by rw [hQL]; linarith
    -- the chain's top box at `x'` lies in `K_{0,R}`
    have hbox : ∀ w : Space p.d, cubicalRadius (w - x') ≤ t18MesoRadius R (c7Nν ε ν) →
        w ∈ cappedConstraint (0 : Space p.d) R := by
      intro w hw
      exact t18o17_box_sub_capped_of_label (z := x') (r := t18MesoRadius R (c7Nν ε ν) / 4)
        (by linarith) (by linarith) (by linarith) w (by linarith)
    have hsp := o13c7b_span4_site p D c hcpos hεc hAHc hR hNm hgood.1.1 i.1 x' i.2.1 hlev2 hx'i'
      hsum hbox L Q hgeo hunit h0 hL τ₁ h1 τ₂ h2 (by rw [hQP]; exact hr1) (by rw [hQP]; exact hr2)
    -- the terminal term is absorbed by the label unit
    set nn : ℕ := (t18MesoLevel R (c7Nν ε ν) - (i.2.1 + 2)).toNat with hnn
    have hqq : 0 ≤ (εc / (1 + εc)) ^ nn := pow_nonneg (div_nonneg hεc.le (by linarith)) _
    have ht1 : (εc / (1 + εc)) ^ nn * (AUp + 2 * s18RecEta B₀ C ε) ≤ ε ^ B₀ / 2 :=
      hterm ε hε R hR e b i (hsub hi)
    have hu_i : assemblyQ b * i11RawUnit p c R 0 ω ≤ i11RawUnit p c (t18c4radR i) i.1 ω :=
      (hunitR i hi).1
    have hT : (εc / (1 + εc)) ^ nn * L ≤ i11RawUnit p c (t18c4radR i) i.1 ω := by
      calc (εc / (1 + εc)) ^ nn * L
          ≤ (εc / (1 + εc)) ^ nn * ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) :=
            mul_le_mul_of_nonneg_left hLle hqq
        _ = (εc / (1 + εc)) ^ nn * (AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω := by ring
        _ ≤ ε ^ B₀ / 2 * i11RawUnit p c R 0 ω := mul_le_mul_of_nonneg_right ht1 hS0
        _ ≤ assemblyQ b * i11RawUnit p c R 0 ω := mul_le_mul_of_nonneg_right hqb hS0
        _ ≤ i11RawUnit p c (t18c4radR i) i.1 ω := hu_i
    have hu0i : 0 < i11RawUnit p c (t18c4radR i) i.1 ω := c7r2_unit_pos hcpos hradpos i.1 ω
    have hmul := mul_le_mul_of_nonneg_right hAHo hu0i.le
    rw [add_mul, one_mul] at hmul
    have hsp' : τ₂ - τ₁ ≤ AHc * ((1 + εc) / εc) * i11RawUnit p c (t18c4radR i) i.1 ω +
        (εc / (1 + εc)) ^ nn * L := hsp
    linarith
  exact o13c7b_builder_at p D E ω R k r f (Sel R e) x y (fun Z => F ε R e b Z.card Z) c (θb b) (bA b)
    U c₁ κ C (ε ^ (B₀ + 1)) aD Θ aH aO K (Work ω) G AUp ε Cw bw (r₁ * R) (N ε) (n ε) (c7Nν ε ν) u v
    (assemblyQ b) S0 a AHo ρc fb bl Arest₀ inact₀ H₀ ArestL inactL
    hR (hcpos R hR) hε0 (hεw ε hε) (hε48 ε hε) (hwin ε hε R hR) hk ha haD haH haO hC
    (assemblyQ_pos b) (hθb b) hρcw hH₀ hArest0 hArestH hinact0 hinactH hinact hr hκ herr hfb
    (fun Z z => hF ε R e b Z.card Z z) hsuppA hUsub hΘw hΘUi hΘU hΘc1 hΘf hΘa hbl (hbA b) hΘb hΘW
    hposW hΘbuf hinactL hArestL hΘrI hΘrG hharmsIn hgood.1.1 hgood.1.2 Q hQP hgeo hunit hcont hQ0 hQL
    huv hband hNk hN hθL hD3a hWS hcertS (fun i hi i' hi' => (hsame i hi i' hi').1) hsep hunitR
    (fun i hi => by have := (hCh i hi).1; omega) hV hspan4 hocc hAHoK hspanC

end PositiveQMetric

#print axioms PositiveQMetric.o13c7b_chainSum_up
#print axioms PositiveQMetric.o13c7b_span4
#print axioms PositiveQMetric.o13c7b_pathArm
#print axioms PositiveQMetric.o13c7b_builder_at
#print axioms PositiveQMetric.o13c7b_span4_site
#print axioms PositiveQMetric.o13c7b_field_mono
#print axioms PositiveQMetric.o13c7bV_holds
