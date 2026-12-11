import PositiveQMetric.S18.O13C7

/-!
# O16C7: the C7 builder with its separation exposed (finding B4)

The record's survivors are allowed subsets for the **core's** separation `Lc'.Hsep`, while O11C7
(`t18F4_o11C7pc`) proves the span event on the subsets allowed at `Hsep₁ = 2·t18MesoRadius R (c7Nν ε ν) + εR`.
The builder field `T18PDc3cCoreBuilderFieldC7` (used by `T18F4O13C7b` and `T18F4O13C7bV`) concludes only
`(2 + gm)·radM ≤ Lc'.Hsep`, so the assembly cannot compare the two. The builder's proof sets
`Hsep := 2·t18MesoRadius R Nm + εR` (`O13C7Builder.lean:517`). This file copies `o13c7b_builder_at` and
`o13c7bV_holds` (proofs verbatim) with one more conjunct, `Lc'.Hsep = 2·t18MesoRadius R (c7Nν ε ν) + εR`:
`T18PDc3cCoreBuilderFieldC7H`, `o16c7_builder_atH`, `T18F4O13C7bVH`, **`o16c7_o13c7bVH_holds`**, and the
forgetful map `o16c7_field_of_fieldH`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The C7 core builder at every realization of `hlabCR`** (`T18PDc3cCoreBuilderFieldG` at C7,
§K5 item 7 / §K′3 item 9): for every antecedent of `hlabCR`, every central interval `[u, v]` in the
window band and every label set of a bin satisfying the premise `Prem`, a C7 survivor core
`S18SurvivorLabelCoreRWSPdC6` on exactly that set with the record's conjuncts (`L.z = t18c4zR`,
`L.rad = t18c4radR / 2`, `L.gm = 4`, `L.wm = 2·K.wm`, `aD ≤ L.a`, `(2 + L.gm)·L.radM ≤ L.Hsep`). -/
def T18PDc3cCoreBuilderFieldC7H (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ)
    (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ)
    (aD : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (K : T18C7Consts) (ν : ℝ) (Prem : T18C7PremT p M J) : Prop :=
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
    Prem Sel ε R hR e ω u v b S0 →
    ∃ Lc' : S18SurvivorLabelCoreRWSPdC6 p D E ω R k r (assemblyQ b) f (Sel R e)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun Z => F ε R e b Z.card Z) c
        (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
      Lc'.S0 = S0 ∧ (∀ i ∈ S0, Lc'.z i = t18c4zR i ∧ Lc'.rad i = t18c4radR i / 2) ∧
        (Lc'.gm = 4 ∧ Lc'.wm = 2 * K.wm) ∧ aD ≤ Lc'.a ∧ (2 + Lc'.gm) * Lc'.radM ≤ Lc'.Hsep ∧
          Lc'.Hsep = 2 * t18MesoRadius R (c7Nν ε ν) + ε * R

open Classical in
/-- **The C7 survivor core builder at one realization** (QAUDIT-9 §K5 item 7 / §K′3 item 9 / §K″2
item 9, corrected per ruling Q67). At good fields `ω` for `D` and `E`, along the common path
`P = s18CommonUnitPath` on `[0, L]` (a unit-speed constrained geodesic `Q`, from `x` to `y`), with the
crossing portion `[u, v]` in the band `11R/8 ≤ |·|_∞ ≤ 13R/8`, for a label set `S0` with D3a's labels
(`T18PDc3aLabelAt`), `t18WorkC7`, the certificates, one common level, the colour separation at
`K.wm`, the unit range, the labels strictly below the mesoscopic top `t18MesoLevel R Nm`, a deep
visit `< r/4` (the core's `hvisit` at `rad = r/2`), the label's `4r`-box span `≤ AHo·u` with O17's
occupation event at `AHo ≤ K.ℓp`, and the span fields `T18CoreSpanAtC7` at
`Hsep = 2·t18MesoRadius R Nm + εR`: the C7 core `S18SurvivorLabelCoreRWSPdC6` exists on exactly `S0`
with the record's conjuncts. Its fields: `z = t18c4zR`, `rad = r/2`, `gm = 4`, `wm = 2·K.wm`,
`m = aH·u` (Work's inner shell `[r/2, r]`), `mO = aO·u` (Work's outer shell `[4r, 8r]`), the far-gap
insertion from the harms input (O5C7) along the path, the span window from D3a's mesoscopic window,
`radM = r/2` at the common level, the label's working data in macro coordinates (as the C4 builder
`t18cb_builder_at`). -/
theorem o16c7_builder_atH (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (ω : Distribution p.d) (R : ℝ) (k r : ℕ) (f : T18C4Lab p.d → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R)
    (Fb : Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θb bA : ℝ) (U : T18C4Lab p.d → Set (Space p.d)) (c₁ κ C δ : ℝ)
    (aD : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH aO : ℝ) (K : T18C7Consts)
    (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₀ : ℝ) (N n Nm : ℕ)
    (u v q : ℝ) (S0 : Finset (T18C4Lab p.d)) (a AHo : ℝ)
    -- design constants
    (ρc fb bl Arest₀ inact₀ H₀ ArestL inactL : ℝ)
    (hR : 0 < R) (hcR : 0 < c R) (hε0 : 0 < ε) (hεw : K.wm * ε ≤ 1 / 16) (hε48 : 48 * ε ≤ 1)
    (hwinb : 2 * t18MesoRadius R Nm + 3 * (ε * R) ≤ r₀ / bw ^ N)
    (hk : 1 ≤ k) (ha : 0 < a) (haD : aD ≤ a) (haH : a ≤ aH) (haO : a ≤ aO) (hC : 0 < C)
    (hq : 0 < q) (hθb : θb = a / 2 * k * q) (hρcw : ρc ≤ K.wm)
    (hH₀ : 1 ≤ H₀) (hArest0 : 0 ≤ Arest₀) (hArestH : Arest₀ ≤ H₀) (hinact0 : 0 ≤ inact₀)
    (hinactH : inact₀ ≤ H₀) (hinact : inact₀ < C * (a / 2) / 16)
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)) * k)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)))
    (herr : δ / q ≤ C * (a / 2) / 4)
    (hfb : ∀ i z, |f i z| ≤ fb) (hFb : ∀ Z z, Fb Z z = ∑ i ∈ Z, f i z)
    (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    (hUsub : ∀ i, U i ⊆ s18CBall (t18c4zR i) (K.wm * t18c4radR i))
    (hΘw : ∀ i w, (t18c4Θ Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w))
    (hΘUi : ∀ i, (t18c4Θ Θ i).base.Ui ⊆ s18CBall (t18c4zR i) (K.wm * t18c4radR i))
    (hΘU : ∀ i, (t18c4Θ Θ i).base.U ⊆ U i)
    (hΘc1 : ∀ i, (t18c4Θ Θ i).base.c1 ≤ c₁)
    (hΘf : ∀ i x, (t18c4Θ Θ i).base.f x ≤ 0 → f i x ≤ 0)
    (hΘa : ∀ i, 0 ≤ (t18c4Θ Θ i).base.a ∧ (t18c4Θ Θ i).base.a ≤ aH * c (t18c4radR i))
    (hbl : 0 ≤ bl) (hbA : bA ≤ bl * q)
    (hΘb : ∀ i, bl * c (t18c4radR i) ≤ (t18c4Θ Θ i).base.b)
    (hΘW : ∀ i, IsOpen (t18c4Θ Θ i).base.W ∧
      (t18c4Θ Θ i).base.W ⊆ {w | cubicalRadius (w - t18c4zR i) < ρc * t18c4radR i})
    (hposW : ∀ i w, 0 < f i w → w ∈ (t18c4Θ Θ i).base.W)
    (hΘbuf : ∀ i m, (t18c4Θ Θ i).base.buffers m ⊆ s18CBall (t18c4zR i) (K.wm * t18c4radR i))
    (hinactL : 0 ≤ inactL ∧ inactL ≤ inact₀) (hArestL : 0 ≤ ArestL ∧ ArestL ≤ Arest₀)
    (hΘrI : ∀ i, (t18c4Θ Θ i).base.rInactive ≤ ENNReal.ofReal (inactL * c (t18c4radR i)))
    (hΘrG : ∀ i, (t18c4Θ Θ i).base.rGeneral ≤ ENNReal.ofReal (ArestL * c (t18c4radR i)))
    (hharmsIn : T18HarmsInputC7 p D c K Θ)
    -- the realization
    (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E)
    (Q : ℝ → cappedConstraint (0 : Space p.d) R)
    (hQP : ∀ τ, (Q τ : Space p.d) =
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ)
    (hgeo : ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω))
    (hunit : HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d))
      (Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω)))
    (hcont : ContinuousOn (fun τ => (Q τ : Space p.d))
      (Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω)))
    (hQ0 : (Q 0 : Space p.d) = x)
    (hQL : (Q (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) : Space p.d) = y)
    (huv : u < v)
    (hband : ∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R)
        x y ω τ) ∧
      cubicalRadius (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ) ≤
        13 * R / 8)
    -- the label set
    (hNk : 2 * k ≤ S0.card)
    (hN : 2 * ⌊(Cw / (1 + Cw)) ^ n * s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω /
      (a * q * i11RawUnit p c R 0 ω)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card)
    (hθL : a / 2 * k * q * i11RawUnit p c R 0 ω ≤
      s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω)
    (hlab : ∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
      T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
        aH AH ε R Cw bw r₀ N n
        (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω)
        (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) u v t i.2.1 i.1)
    (hWS : ∀ i ∈ S0, t18WorkC7 p D E c aH aO K Θ ω i.1 i.2.1)
    (hcertS : ∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i)
    (hsame : ∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1)
    (hsep : ∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
      K.wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1))
    (hunitR : ∀ i ∈ S0, q * i11RawUnit p c R 0 ω ≤ i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * q * i11RawUnit p c R 0 ω)
    (hmeso : ∀ i ∈ S0, i.2.1 + 1 < t18MesoLevel R Nm)
    (hdeep : ∀ i ∈ S0, ∃ τ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω),
      cubicalRadius (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ - i.1) <
        t18c4radR i / 4)
    (hspan4 : ∀ i ∈ S0,
      ∀ τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω),
      ∀ τ₂ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω),
      cubicalRadius (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ₁ - i.1) ≤
        4 * t18c4radR i →
      cubicalRadius (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ₂ - i.1) ≤
        4 * t18c4radR i →
      τ₂ - τ₁ ≤ AHo * i11RawUnit p c (t18c4radR i) i.1 ω)
    (hocc : ∀ i ∈ S0, ω ∈ c7OccEvent p D c K AHo i.1 (t18c4radR i))
    (hAHo : AHo ≤ K.ℓp)
    (hspanC : T18CoreSpanAtC7 p D ω f Sel Fb Θ S0 (2 * t18MesoRadius R Nm + ε * R)) :
    ∃ Lc' : S18SurvivorLabelCoreRWSPdC6 p D E ω R k r q f Sel x y Fb c θb U bA c₁ κ C δ,
      Lc'.S0 = S0 ∧ (∀ i ∈ S0, Lc'.z i = t18c4zR i ∧ Lc'.rad i = t18c4radR i / 2) ∧
        (Lc'.gm = 4 ∧ Lc'.wm = 2 * K.wm) ∧ aD ≤ Lc'.a ∧ (2 + Lc'.gm) * Lc'.radM ≤ Lc'.Hsep ∧
          Lc'.Hsep = 2 * t18MesoRadius R Nm + ε * R := by
  obtain ⟨Λw, hinterS, hspanSS, hAΛS⟩ := hspanC
  set P := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω with hPdef
  set L := s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω with hLdef
  set S := i11RawUnit p c R 0 ω with hSdef
  have hS : 0 < S := mul_pos hcR (Real.exp_pos _)
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hc0 : ∀ w : Space p.d, cubicalRadius (w - 0) = cubicalRadius w := fun w => by rw [sub_zero]
  have hwm8 : 8 ≤ K.wm := K.wm_ge
  have hρc : K.ρc = 2 := K.ρc_eq
  have hQfun : (fun s => (Q s : Space p.d)) = P := funext hQP
  have hP0 : P 0 = x := by rw [← hQP, hQ0]
  have hPL : P L = y := by rw [← hQP, hQL]
  have hL0 : 0 ≤ L := hgeo.1.1
  -- the label times
  have hlab' : ∀ i, ∃ t : ℝ, i ∈ S0 → t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4) ∧
      T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
        aH AH ε R Cw bw r₀ N n P L u v t i.2.1 i.1 := by
    intro i
    by_cases hi : i ∈ S0
    · obtain ⟨t, ht, hl⟩ := hlab i hi
      exact ⟨t, fun _ => ⟨ht, hl⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose τf hτf using hlab'
  have hdeep' : ∀ i, ∃ t : ℝ, i ∈ S0 → t ∈ Icc 0 L ∧ cubicalRadius (P t - i.1) < t18c4radR i / 4 := by
    intro i
    by_cases hi : i ∈ S0
    · obtain ⟨t, ht, hl⟩ := hdeep i hi
      exact ⟨t, fun _ => ⟨ht, hl⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose τd hτd using hdeep'
  -- the per-label geometry
  have hfacts : ∀ i ∈ S0, t18c4radR i ≤ ε * R ∧ R + 2 * t18c4radR i ≤ cubicalRadius i.1 ∧
      R ≤ cubicalRadius i.1 ∧ cubicalRadius i.1 ≤ 2 * R ∧
      R / 16 < cubicalRadius ((x : Space p.d) - i.1) ∧
      R / 16 < cubicalRadius ((y : Space p.d) - i.1) := by
    intro i hi
    obtain ⟨ht, hl⟩ := hτf i hi
    obtain ⟨⟨-, hj1, -⟩, hvis, -, -, hf0, hfL, hlo, hhi, -⟩ := hl
    have hrad : t18c4radR i ≤ ε * R := hj1.2
    have htuv : τf i ∈ Icc u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hb1 := (hband (τf i) htuv).1
    have htri := cubicalRadius_sub_le (P (τf i)) i.1 0
    rw [hc0, hc0] at htri
    have hvis' : cubicalRadius (P (τf i) - i.1) < t18c4radR i / 2 := hvis
    have hradpos : 0 < t18c4radR i := t18c4radR_pos i
    refine ⟨hrad, ?_, hlo, hhi, ?_, ?_⟩
    · nlinarith
    · rw [← hP0]; exact hf0
    · rw [← hPL]; exact hfL
  have hradε : ∀ i ∈ S0, K.wm * t18c4radR i ≤ R / 16 := by
    intro i hi
    have h1 := (hfacts i hi).1
    have hw0 : 0 ≤ K.wm := by linarith
    calc K.wm * t18c4radR i ≤ K.wm * (ε * R) := mul_le_mul_of_nonneg_left h1 hw0
      _ = (K.wm * ε) * R := by ring
      _ ≤ 1 / 16 * R := mul_le_mul_of_nonneg_right hεw hR.le
      _ = R / 16 := by ring
  have hxfarW : ∀ i ∈ S0, K.wm * t18c4radR i < cubicalRadius ((x : Space p.d) - i.1) :=
    fun i hi => lt_of_le_of_lt (hradε i hi) (hfacts i hi).2.2.2.2.1
  have hyfarW : ∀ i ∈ S0, K.wm * t18c4radR i < cubicalRadius ((y : Space p.d) - i.1) :=
    fun i hi => lt_of_le_of_lt (hradε i hi) (hfacts i hi).2.2.2.2.2
  have h4W : ∀ i ∈ S0, 4 * t18c4radR i ≤ K.wm * t18c4radR i := fun i _ =>
    mul_le_mul_of_nonneg_right (by linarith) (t18c4radR_pos i).le
  -- the label unit and the recentring constant
  have hunitc : ∀ i, (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * c (t18c4radR i) =
      i11RawUnit p c (t18c4radR i) i.1 ω := by
    intro i
    unfold i11RawUnit
    rw [← Real.exp_neg, mul_neg, neg_neg, mul_comm]
  have hsupp2 : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i} :=
    fun i => (hsuppA i).trans fun w hw => hw.2
  -- the macro unit is unchanged by the bumps of a subfamily
  have hinvZ : ∀ Z ⊆ S0, i11RawUnit p c R 0 (addFun ω (-Fb Z)) = S := by
    intro Z hZ
    rw [hSdef]
    unfold i11RawUnit
    rw [t18cb_sphereAvg_addFun_eq_of_vanish ω R 0 (-Fb Z) (fun w hw => ?_)]
    rw [ContinuousMap.neg_apply, hFb, neg_eq_zero]
    refine Finset.sum_eq_zero fun i' hi' => t18cb_f_eq_zero (hsupp2 i') ?_
    have hrs := t18cb_rad_sphere_le (d := p.d) hR.le hw
    have hfar := (hfacts i' (hZ hi')).2.1
    have htri := cubicalRadius_sub_le i'.1 ((0 : Space p.d) + R • w) 0
    rw [hc0, hc0, cubicalRadius_sub_comm] at htri
    show 2 * t18c4radR i' ≤ cubicalRadius ((0 : Space p.d) + R • w - i'.1)
    linarith
  -- the label's `4r`-box lies in `K_{0,R}`
  have hbox4 : ∀ i ∈ S0, ∀ w : Space p.d, cubicalRadius (w - i.1) ≤ 4 * t18c4radR i →
      w ∈ cappedConstraint (0 : Space p.d) R := by
    intro i hi w hw
    have htri1 := cubicalRadius_sub_le w i.1 0
    have htri2 := cubicalRadius_sub_le i.1 w 0
    rw [hc0, hc0] at htri1 htri2
    rw [cubicalRadius_sub_comm] at htri2
    have hlo' := (hfacts i hi).2.2.1
    have hhi' := (hfacts i hi).2.2.2.1
    have h4 := h4W i hi
    have h16 := hradε i hi
    refine ⟨?_, ?_⟩
    · rw [hc0]; linarith
    · rw [hc0]; linarith
  -- the path arm clause at every label (`4r`-box span, O17's occupation event)
  have hArm : ∀ i ∈ S0, T18PathArmClauseC7 p c K i.1 (t18c4radR i) ω
      (fun τ => (Q τ : Space p.d)) L := by
    intro i hi
    have hu0' : 0 ≤ i11RawUnit p c (t18c4radR i) i.1 ω :=
      le_trans (mul_pos hq hS).le (hunitR i hi).1
    have h4 := h4W i hi
    refine o13c7b_pathArm p D c K hAHo i.1 (t18c4radR i) hu0' R L Q hgeo hunit
      (fun τ₁ h₁ τ₂ h₂ hr₁ hr₂ => hspan4 i hi τ₁ h₁ τ₂ h₂ (by rw [← hQP]; exact hr₁)
        (by rw [← hQP]; exact hr₂)) (hocc i hi) ?_ ?_ ?_ ?_ (hbox4 i hi)
    · rw [hQ0]; exact (hfacts i hi).2.2.2.2.1
    · rw [hQL]; exact (hfacts i hi).2.2.2.2.2
    · rw [hQ0]; exact lt_of_le_of_lt h4 (hxfarW i hi)
    · rw [hQL]; exact lt_of_le_of_lt h4 (hyfarW i hi)
  -- the common level and `radM`
  have hne : S0.Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨i₀, hi₀⟩ := hne
  have hrad₀ : ∀ i ∈ S0, t18c4radR i = t18c4radR i₀ := by
    intro i hi
    show (64 : ℝ) ^ (i.2.1 + 1) = (64 : ℝ) ^ (i₀.2.1 + 1)
    rw [hsame i hi i₀ hi₀]
  have hr₀ε : t18c4radR i₀ ≤ ε * R := (hfacts i₀ hi₀).1
  have hr₀M : t18c4radR i₀ ≤ t18MesoRadius R Nm := by
    show (64 : ℝ) ^ (i₀.2.1 + 1) ≤ 4 * (64 : ℝ) ^ t18MesoLevel R Nm
    have h1 : (64 : ℝ) ^ (i₀.2.1 + 1) ≤ (64 : ℝ) ^ t18MesoLevel R Nm :=
      zpow_le_zpow_right₀ (by norm_num) (hmeso i₀ hi₀).le
    have h2 : (0 : ℝ) < (64 : ℝ) ^ t18MesoLevel R Nm := zpow_pos (by norm_num) _
    linarith
  refine ⟨{
    S0 := S0
    ξ := p.ξ.1
    hξ := hξ.le
    hk := hk
    hNk := hNk
    z := t18c4zR
    rad := fun i => t18c4radR i / 2
    m := fun i => aH * i11RawUnit p c (t18c4radR i) i.1 ω
    hrad := fun i _ => by have := t18c4radR_pos i; positivity
    gm := 4
    wm := 2 * K.wm
    hgm := by norm_num
    hgw := by linarith
    hsuppf := fun i _ => (hsupp2 i).trans fun w hw => by
      show cubicalRadius (w - t18c4zR i) < 4 * (t18c4radR i / 2)
      have : 4 * (t18c4radR i / 2) = 2 * t18c4radR i := by ring
      rw [this]; exact hw
    hcolor := fun i hi j hj hij => by
      show 2 * K.wm * (t18c4radR i / 2 + t18c4radR j / 2) < cubicalRadius (t18c4zR i - t18c4zR j)
      have e : 2 * K.wm * (t18c4radR i / 2 + t18c4radR j / 2) =
          K.wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (j.2.1 + 1)) := by
        unfold t18c4radR; ring
      rw [e]; exact hsep i hi j hj hij
    hxfar := fun i hi => by
      show 2 * 4 * (t18c4radR i / 2) < cubicalRadius ((x : Space p.d) - t18c4zR i)
      have e : 2 * 4 * (t18c4radR i / 2) = 4 * t18c4radR i := by ring
      rw [e]; exact lt_of_le_of_lt (h4W i hi) (hxfarW i hi)
    hyfar := fun i hi => by
      show max (2 * 4 * (t18c4radR i / 2)) (3 * (t18c4radR i / 2)) <
        cubicalRadius ((y : Space p.d) - t18c4zR i)
      have hrp := t18c4radR_pos i
      have e : 2 * 4 * (t18c4radR i / 2) = 4 * t18c4radR i := by ring
      rw [e]
      refine lt_of_le_of_lt (max_le (h4W i hi) ?_) (hyfarW i hi)
      linarith [h4W i hi]
    hlo := fun i hi => by
      show R / 4 + 2 * K.wm * (t18c4radR i / 2) ≤ cubicalRadius (i.1 - 0)
      have e : 2 * K.wm * (t18c4radR i / 2) = K.wm * t18c4radR i := by ring
      rw [e, hc0]
      linarith [(hfacts i hi).2.2.1, hradε i hi]
    hhi := fun i hi => by
      show cubicalRadius (i.1 - 0) + 2 * K.wm * (t18c4radR i / 2) ≤ 4 * R
      have e : 2 * K.wm * (t18c4radR i / 2) = K.wm * t18c4radR i := by ring
      rw [e, hc0]
      linarith [(hfacts i hi).2.2.2.1, hradε i hi]
    τ₀ := τd
    hτ₀ := fun i hi => (hτd i hi).1
    hvisit := fun i hi => by
      show cubicalRadius (P (τd i) - t18c4zR i) < t18c4radR i / 2 / 2
      have e : t18c4radR i / 2 / 2 = t18c4radR i / 4 := by ring
      rw [e]; exact (hτd i hi).2
    hlow := fun i hi => (hWS i hi).2.1
    mO := fun i => aO * i11RawUnit p c (t18c4radR i) i.1 ω
    hlowO := fun i hi => (c7r_hlowO_of_work (hWS i hi).2.2 haO ha.le (mul_pos hq hS).le
      (hunitR i hi).1).1
    aI := fun i => (t18c4Θ Θ i).base.a / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
    haI := fun i _ => div_nonneg (hΘa i).1 (Real.exp_pos _).le
    elig := fun i => {uv | (D ω).toExtMetric.weightedDistOn (fun z' => Real.exp (-p.ξ.1 * f i z'))
      (s18CBall (t18c4zR i) (2 * K.wm * (t18c4radR i / 2))) uv <
        ENNReal.ofReal ((t18c4Θ Θ i).base.a /
          Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1) / 2)}
    hinsE := fun i _ u' v' huv' => huv'
    heligD := fun i hi τ hτ hΓ σ hσ0 hστ hfar hgap => by
      have hball : 4 * (t18c4radR i / 2) = K.ρc * t18c4radR i := by rw [hρc]; ring
      have hfar2 : 2 * 4 * (t18c4radR i / 2) = 2 * K.ρc * t18c4radR i := by rw [hρc]; ring
      rw [hball] at hΓ hgap ⊢
      rw [hfar2] at hfar
      obtain ⟨k', -, henv⟩ := (hWS i hi).1
      have hLfar : 2 * K.ρc * t18c4radR i ≤ cubicalRadius ((Q L : Space p.d) - i.1) := by
        rw [hQL, hρc]
        have := h4W i hi
        have := hyfarW i hi
        linarith
      obtain ⟨PQ, hPQ, h0, h1⟩ := hharmsIn ω hωD i henv R L Q hgeo hunit hcont (hArm i hi) hLfar
        τ hτ (by rw [hQP]; exact hΓ) σ hσ0 hστ (by rw [hQP]; exact hfar)
        (fun s hs => by rw [hQP]; exact hgap s hs)
      have hins := t18pdc3bR4_insertion D E (t18c4radR i) i.1 (t18c4Θ Θ i) (hcertS i hi)
        (Real.exp_pos _) (t18cb_rec_eq_scale p D hωD _ _)
        (S := s18CBall (t18c4zR i) (2 * K.wm * (t18c4radR i / 2)))
        (fun w hw => by
          have e : 2 * K.wm * (t18c4radR i / 2) = K.wm * t18c4radR i := by ring
          rw [e]; exact hΘUi i hw)
        (fun x' _ => hΘw i x') hPQ
      rw [h0, h1, hQfun, hQP τ] at hins
      exact hins
    a := a
    S := S
    hq := hq
    hS := hS
    ha := ha
    hmcharge := fun i hi => by
      show (t18c4Θ Θ i).base.a / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1) ≤
        aH * i11RawUnit p c (t18c4radR i) i.1 ω
      rw [← hunitc, div_eq_mul_inv]
      have he : 0 ≤ (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
        inv_nonneg.2 (Real.exp_pos _).le
      calc (t18c4Θ Θ i).base.a * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹
          ≤ aH * c (t18c4radR i) * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
            mul_le_mul_of_nonneg_right (hΘa i).2 he
        _ = aH * ((Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * c (t18c4radR i)) := by
            ring
    hmLB := fun i hi => by
      show a * q * S ≤ aH * i11RawUnit p c (t18c4radR i) i.1 ω
      have h1 := (hunitR i hi).1
      have hqS : 0 ≤ q * S := (mul_pos hq hS).le
      calc a * q * S = a * (q * S) := by ring
        _ ≤ aH * (q * S) := mul_le_mul_of_nonneg_right haH hqS
        _ ≤ aH * i11RawUnit p c (t18c4radR i) i.1 ω :=
            mul_le_mul_of_nonneg_left h1 (ha.le.trans haH)
    hmOLB := fun i hi => (c7r_hlowO_of_work (hWS i hi).2.2 haO ha.le (mul_pos hq hS).le
      (hunitR i hi).1).2
    Hsep := 2 * t18MesoRadius R Nm + ε * R
    Λ := (Cw / (1 + Cw)) ^ n * L
    radM := t18c4radR i₀ / 2
    hradM := fun i hi => by
      show t18c4radR i / 2 ≤ t18c4radR i₀ / 2
      rw [hrad₀ i hi]
    hspanF := fun i hi => by
      obtain ⟨t₁, t₂, h12, hlen, hwin'⟩ := (hτf i hi).2.2.2.2.2.2.2.2.2
      refine ⟨t₁, t₂, h12, hlen, fun τ hτ hball => hwin' τ hτ ?_⟩
      refine hball.trans ?_
      calc 2 * t18MesoRadius R Nm + ε * R + 4 * (t18c4radR i₀ / 2)
          ≤ 2 * t18MesoRadius R Nm + 3 * (ε * R) := by linarith
        _ ≤ r₀ / bw ^ N := hwinb
    hN := hN
    hFof := fun Z z => hFb Z z
    C := C
    Arest := Arest₀
    inactive := inact₀
    δ := δ
    H := H₀
    hC := hC
    hH := hH₀
    hArest0 := hArest0
    hrest := hArestH
    hinact0 := hinact0
    hinactH := hinactH
    hinactive := hinact
    herror := herr
    hr := hr
    hθL := by rw [hθb]; exact hθL
    hθu0 := by rw [hθb]; positivity
    hθ := hθb
    hSu := rfl
    hκ := hκ
    hξeq := rfl
    fb := fb
    hfb := hfb
    hCeq := rfl
    hδeq := rfl
    hUsub := fun i _ => by
      have e : 2 * K.wm * (t18c4radR i / 2) = K.wm * t18c4radR i := by ring
      show U i ⊆ s18CBall (t18c4zR i) (2 * K.wm * (t18c4radR i / 2))
      rw [e]; exact hUsub i
    buffers := fun i => (t18c4Θ Θ i).base.buffers
    hbufK := fun i hi m w hw => by
      have hw' : cubicalRadius (w - i.1) ≤ K.wm * t18c4radR i := hΘbuf i m hw
      have htri1 := cubicalRadius_sub_le w i.1 0
      have htri2 := cubicalRadius_sub_le i.1 w 0
      rw [hc0, hc0] at htri1 htri2
      rw [cubicalRadius_sub_comm] at htri2
      have hlo' := (hfacts i hi).2.2.1
      have hhi' := (hfacts i hi).2.2.2.1
      have hr16 := hradε i hi
      refine ⟨?_, ?_⟩
      · rw [hc0]; linarith
      · rw [hc0]; linarith
    wS := fun i => ⇑(t18c4Θ Θ i).base.w.toContinuousMap
    hwS := fun i _ w _ => hΘw i w
    thr := fun _ i => (t18c4Θ Θ i).base.b / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
    hthr := fun Z hZ i hi => by
      show bA * i11RawUnit p c R 0 (addFun ω (-Fb Z)) ≤
        (t18c4Θ Θ i).base.b / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
      rw [hinvZ Z hZ.1, div_eq_mul_inv]
      have he : 0 ≤ (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
        inv_nonneg.2 (Real.exp_pos _).le
      have h1 := (hunitR i (hZ.1 hi)).1
      calc bA * S ≤ bl * q * S := mul_le_mul_of_nonneg_right hbA hS.le
        _ = bl * (q * S) := by ring
        _ ≤ bl * i11RawUnit p c (t18c4radR i) i.1 ω := mul_le_mul_of_nonneg_left h1 hbl
        _ = bl * c (t18c4radR i) * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ := by
            rw [← hunitc]; ring
        _ ≤ (t18c4Θ Θ i).base.b * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
            mul_le_mul_of_nonneg_right (hΘb i) he
    W := fun i => (t18c4Θ Θ i).base.W
    hWopen := fun i _ => (hΘW i).1
    hposW := fun i _ w hw => hposW i w hw
    hxW := fun i hi hxW' => by
      have h1 := (hΘW i).2 hxW'
      have h2 : ρc * t18c4radR i ≤ K.wm * t18c4radR i :=
        mul_le_mul_of_nonneg_right hρcw (t18c4radR_pos i).le
      exact lt_irrefl _ ((h1.trans_le h2).trans (hxfarW i hi))
    hyW := fun i hi hyW' => by
      have h1 := (hΘW i).2 hyW'
      have h2 : ρc * t18c4radR i ≤ K.wm * t18c4radR i :=
        mul_le_mul_of_nonneg_right hρcw (t18c4radR_pos i).le
      exact lt_irrefl _ ((h1.trans_le h2).trans (hyfarW i hi))
    hinter := hinterS
    B := fun i => (t18c4Θ Θ i).base.B
    A := fun i => (t18c4Θ Θ i).base.A / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
    hwSle := fun i _ w => le_of_eq (hΘw i w)
    Λw := Λw
    hspanS := fun Z hZ _ => hspanSS Z hZ
    hAΛ := hAΛS
    hpath := fun Z hZ _ i hi P' hP' => by
      have hiS := hZ.1 hi
      have hc₀ : 0 < Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1) := Real.exp_pos _
      have hinv0 : ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc₀)).ne'
      have hbud : ∀ (Lb Mb : ℝ), 0 ≤ Lb → Lb ≤ Mb → ∀ a' : ℝ≥0∞,
          a' < ENNReal.ofReal (Lb * c (t18c4radR i)) →
          ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * a' <
            ENNReal.ofReal (2 * Mb * q * S) := by
        intro Lb Mb hLb hLM a' ha'
        refine (ENNReal.mul_lt_mul_right hinv0 ENNReal.ofReal_ne_top ha').trans_le ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc₀.le)]
        apply ENNReal.ofReal_le_ofReal
        have h2 := (hunitR i hiS).2
        have hqS : 0 ≤ 2 * q * S := by positivity
        calc (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * (Lb * c (t18c4radR i))
            = Lb * i11RawUnit p c (t18c4radR i) i.1 ω := by rw [← hunitc]; ring
          _ ≤ Lb * (2 * q * S) := mul_le_mul_of_nonneg_left h2 hLb
          _ ≤ Mb * (2 * q * S) := mul_le_mul_of_nonneg_right hLM hqS
          _ = 2 * Mb * q * S := by ring
      exact t18cb_pathObligation_of_cert p D E hωD hωE (hcertS i hiS) (hΘU i) le_rfl (hΘc1 i)
        (hΘf i) (fun a' ha' => hbud inactL inact₀ hinactL.1 hinactL.2 a' (ha'.trans_le (hΘrI i)))
        (fun a' ha' => hbud ArestL Arest₀ hArestL.1 hArestL.2 a' (ha'.trans_le (hΘrG i))) P' hP' },
    rfl, fun i _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, haD, ?_, rfl⟩
  show (2 + 4) * (t18c4radR i₀ / 2) ≤ 2 * t18MesoRadius R Nm + ε * R
  linarith

open Classical in
set_option linter.unusedVariables false in
/-- **O13C7, corrected and provable** (`T18F4O13C7b` of `C7Rev3.lean` with four repairs): the same
binders and hypotheses, plus `hν : 0 < ν` (depth `c7Nν ε ν ≥ 1`), `hB₀ : 0 ≤ B₀` (`ε^{B₀}/2 ≤ q_b`) and
`hwmK : wm = K.wm` (the record's `L.wm = 2·K.wm`); the conclusion is the builder field at
`t18PremC7pcV` (`t18PremC7pc` ∧ the deep visit (V)). The span input `hspanIn` stays at `t18PremC7pc`,
as `t18F4_o11C7pc` + `t18F4_o12C7A` deliver it. -/
def T18F4O13C7bVH (p : Parameters) : Prop :=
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
    T18PDc3cCoreBuilderFieldC7H p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f U F σ
      r k θ v₀ κ θb bA c₁ εMax₀ aD Work G Lcap ρ Ex K ν
      (t18PremC7pcV p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν mE Work G AUp Cw bw r₁
        n N profL v₀ wm a)

/-- **O13C7 (corrected) is proved.** At every antecedent of `hlabCR`: the common path is a unit-speed
constrained geodesic (`t18c4_commonPath_geodesic`); at each label the `4r`-box span comes from (C) in site
form one chain level up (`o13c7b_span4_site`), with the top box at the chain centre `x'` inside `K_{0,R}`
and the ends `R/16`-far from `x'` by the band (depth `≥ 1`, `r ≤ εR ≤ R/48`); the terminal term is
absorbed by the label unit (`hterm`, the menu cap `L ≤ (AUp + 2η)·u_R(0)`, `ε^{B₀}/2 ≤ q_b ≤ u_i/u_R(0)`),
so the span is `≤ (AHc(1+εc)/εc + 1)·u_i ≤ AHo·u_i`; then the per-realization builder
`o13c7b_builder_at` with the deep visit (V), O17's occupation event and the span input. -/
theorem o16c7_o13c7bVH_holds (p : Parameters) : T18F4O13C7bVH p := by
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
  exact o16c7_builder_atH p D E ω R k r f (Sel R e) x y (fun Z => F ε R e b Z.card Z) c (θb b) (bA b)
    U c₁ κ C (ε ^ (B₀ + 1)) aD Θ aH aO K (Work ω) G AUp ε Cw bw (r₁ * R) (N ε) (n ε) (c7Nν ε ν) u v
    (assemblyQ b) S0 a AHo ρc fb bl Arest₀ inact₀ H₀ ArestL inactL
    hR (hcpos R hR) hε0 (hεw ε hε) (hε48 ε hε) (hwin ε hε R hR) hk ha haD haH haO hC
    (assemblyQ_pos b) (hθb b) hρcw hH₀ hArest0 hArestH hinact0 hinactH hinact hr hκ herr hfb
    (fun Z z => hF ε R e b Z.card Z z) hsuppA hUsub hΘw hΘUi hΘU hΘc1 hΘf hΘa hbl (hbA b) hΘb hΘW
    hposW hΘbuf hinactL hArestL hΘrI hΘrG hharmsIn hgood.1.1 hgood.1.2 Q hQP hgeo hunit hcont hQ0 hQL
    huv hband hNk hN hθL hD3a hWS hcertS (fun i hi i' hi' => (hsame i hi i' hi').1) hsep hunitR
    (fun i hi => by have := (hCh i hi).1; omega) hV hspan4 hocc hAHoK hspanC

/-- The exposed builder field forgets to the landed one. -/
theorem o16c7_field_of_fieldH {p : Parameters} {D E : Rule p} [DecidableEq (T18C4Lab p.d)]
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
    {Ex : ℝ → ℝ → Set (Distribution p.d)} {K : T18C7Consts} {ν : ℝ} {Prem : T18C7PremT p M J}
    (h : T18PDc3cCoreBuilderFieldC7H p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f U
      F σ r k θ v₀ κ θb bA c₁ εMax₀ aD Work G Lcap ρ Ex K ν Prem) :
    T18PDc3cCoreBuilderFieldC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f U F σ
      r k θ v₀ κ θb bA c₁ εMax₀ aD Work G Lcap ρ Ex K Prem := by
  intro Sel hSel ε hε R hR hdens ω hω hbad hgood e he hcap hnm u v hu huv hvL hband b hb S0 hP
  obtain ⟨Lc, h1, h2, h3, h4, h5, -⟩ :=
    h Sel hSel ε hε R hR hdens ω hω hbad hgood e he hcap hnm u v hu huv hvL hband b hb S0 hP
  exact ⟨Lc, h1, h2, h3, h4, h5⟩

end PositiveQMetric

#print axioms PositiveQMetric.o16c7_builder_atH
#print axioms PositiveQMetric.o16c7_o13c7bVH_holds
#print axioms PositiveQMetric.o16c7_field_of_fieldH
