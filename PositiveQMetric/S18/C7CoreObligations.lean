import PositiveQMetric.S18.C7CoreRecord
import PositiveQMetric.S18.T18F4Obligations
import PositiveQMetric.S18.T18F4Gate
import PositiveQMetric.S18.O3C7
import PositiveQMetric.S18.O4BadL
import PositiveQMetric.S18.O5C7
import PositiveQMetric.S18.O6C7r
import PositiveQMetric.S18.O9Nu
import PositiveQMetric.S18.O12C7
import PositiveQMetric.S18.O15Ex
import PositiveQMetric.S18.O16SpanMeas
import PositiveQMetric.S18.C7ProfBridge
/-!
# C7-Core (5/5): field 4's Lean recount at C7 (QAUDIT-9 §K5, §K′3, §K″2, §L)

* `T12F4RecordDataC7` — the C7 record data at T1's collar menus (`T12F4RecordDataC5` with
  `S18PairPredecessorDataRPdC7`), and `s18_asm5PairPredecessorField_of_recordDataC7`.
* The C7 builder premise `T18CoreBuilderPremC7` (§K5 item 7, §K′3 item 9, §K″2 item 9, §L2's (S), (C)
  with the mesoscopic depth `c7Nν ε ν`), packaged as O12C7's premise type by `t18c7Prem`.
* The open items not yet stated in Lean: `T18F4UntouchedC7` (§L2's `c7_untouched`, item 7a),
  `T18F4O11C7` (§K5 item 5 + §L2), `T18F4O13C7` (§K5 item 7 + §K′3 item 9 + §K″2), `T18F4O14C7`
  (§K5 item 8: `t18pdd_hlabLCV_E4` at ledger radius `4·radR` with event 7).
* `T18F4RecountC7` (every item of §K′3 / §K″2, proved ones included), `T18F4O16C7` (the assembly),
  `T18F4ObligationsC7` (exactly the items still open in Lean), `T18F4ObligationsC7.recount` (the proved
  items: O0-Prof, O1C7-X, O3C7, O4, O5C7, O6C7r, O9-ν, O12C7, O15, O16's measurability) and
  `s18_asm5PairPredecessorField_of_obligationsC7`.
-/

noncomputable section

namespace PositiveQMetric

section
open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The record data and its field theorem -/

/-- **Field 4's C7 record data at T1's collar menus** (`T12F4RecordDataC5` with the C7 record). -/
def T12F4RecordDataC7 (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
    ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
    ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
      pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
        S18MenuOutputG p D c AUp pUp (t08gaPt₁ p D c) (t08gaPt₂ p D c) (t08gaU₁ p D c)
          (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ →
        ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
        S18PairPredecessorDataRPdC7 p D E c AUp pUp ARev pRev (t08gaPt₁ p D c) (t08gaPt₂ p D c)
          (t08gaU₁ p D c) (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂

/-- **The field `pairPredecessors` from the C7 record data** (as `s18_asm5PairPredecessorField_of_recordDataC5`). -/
theorem s18_asm5PairPredecessorField_of_recordDataC7 (p : Parameters) (hQ : 0 < Q p)
    (hspanM : S18SpanClauseNullMeas p) (h : T12F4RecordDataC7 p) :
    S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_pathMenusPdC7 p hspanM
    (I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ))
    (S15.t13acm_pairCor139A p (t18pdbc_xferA p hQ) (s09_uniformEstimates_holds p hQ))
    (t08gaPt₁ p) (t08gaPt₂ p) (t08gaU₁ p) (t08gaU₂ p) (t08ga_hmenu p hQ) h

/-! ## §2. The C7 builder premise -/

/-- **The C7 builder's premises on a label set** (`T18CoreBuilderPremG` at C7): QAUDIT-9 §K5 item 7,
§K′3 item 9, §K″2 item 9 and §L2. Against the gate form: D3a's occupation exponent and the cardinality
premise at `n := c7Nν ε ν`; `t18WorkC7` (with `aH aO`) for `t18WorkG`; the chain environment **at the
label's own centre** to the mesoscopic top `t18MesoLevel R (c7Nν ε ν)` with the label's level below it
(§L2 (C), the `t18ChainGridD` conjunct dropped, §K″2); §L2's separation (S)
`2·t18MesoRadius R (c7Nν ε ν) + εR ≤ ρ(z_i − z_i')`; the occupation event `c7OccEvent … (AHc + 1)` for
the gate's path arm clause. -/
def T18CoreBuilderPremC7 (p : Parameters) (D E : Rule p) (ω : Distribution p.d) (R : ℝ) (k : ℕ)
    (c : ℝ → ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH aO : ℝ) (K : T18C7Consts)
    (εc AHc ν : ℝ) (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₀ : ℝ) (N : ℕ)
    (P : ℝ → Space p.d) (L u v : ℝ) {nc J : ℕ} (b : ℕ × Fin nc × Fin J × ℕ)
    (S0 gridb : Finset (T18C4Lab p.d)) (profL : T18C4Lab p.d → Fin J)
    (B₀ v₀ wm a Ccmp Lc : ℝ) : Prop :=
  S0 ⊆ gridb ∧
  v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
  2 * k ≤ S0.card ∧
  2 * ⌊(Cw / (1 + Cw)) ^ (c7Nν ε ν) * L / (a * assemblyQ b * i11RawUnit p c R 0 ω)⌋₊ *
      (k * (k - 1)) + 1 ≤ S0.card ∧
  ε ^ (B₀ + 1) / assemblyQ b ≤ Ccmp * (a / 2) / 4 ∧
  a / 2 * k * assemblyQ b * i11RawUnit p c R 0 ω ≤ Lc ∧
  (∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
    T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
      aH AH ε R Cw bw r₀ N (c7Nν ε ν) P L u v t i.2.1 i.1) ∧
  (∀ i ∈ S0, t18WorkC7 p D E c aH aO K Θ ω i.1 i.2.1) ∧
  (∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i) ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1 ∧ profL i = profL i') ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
    wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1)) ∧
  (∀ i ∈ S0, assemblyQ b * i11RawUnit p c R 0 ω ≤ i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
    i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω) ∧
  -- §L2 (C): the chain at the label's own centre to the mesoscopic top
  (∀ i ∈ S0, t18ChainEnv p D c εc AHc R ω i.1 (t18MesoLevel R (c7Nν ε ν)) (i.2.1 + 1) ∧
    i.2.1 + 1 < t18MesoLevel R (c7Nν ε ν)) ∧
  -- §L2 (S): mesoscopic separation of the selected labels
  (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
    2 * t18MesoRadius R (c7Nν ε ν) + ε * R ≤ cubicalRadius (i.1 - i'.1)) ∧
  -- §K′3 item 9: the occupation clause replaces the gate's path arm clause
  (∀ i ∈ S0, ω ∈ c7OccEvent p D c K (AHc + 1) i.1 (t18c4radR i))

/-- **The C7 premise as O12C7's premise type** (`T18C7PremT`): at an antecedent of `hlabCR`, the
builder premise along the common path of the menu pair (as the gate's O11/O13 instantiate
`T18CoreBuilderPremG`: `AH := AUp`, `r₀ := r₁·R`, `N := N ε`). -/
def t18c7Prem (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (k : ℕ) (v₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (AUp aH aO : ℝ) (K : T18C7Consts)
    (εc AHc ν : ℝ) (Cw bw r₁ : ℝ) (N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) :
    T18C7PremT p M J :=
  fun Sel ε R hR e ω u v b S0 =>
    T18CoreBuilderPremC7 p D E ω R k c Θ aH aO K εc AHc ν (Work ω) G AUp ε Cw bw (r₁ * R) (N ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v b S0 (grid ε R e b) profL
      B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)

/-! ## §3. Item 7a: the untouched annuli (deterministic) -/

/-- **Item 7a, `c7_untouched`** (QAUDIT-9 §L2): every output profile `F_Z = Σ_{j∈Z} f_j`, `Z ⊆ S0`,
vanishes on the label's chain annuli `annulusBox z_i (4·64^l) (4·64^{l+1})` for every level `l` from the
label's own level `i.2.1 + 1` up to (excluding) the mesoscopic top `t18MesoLevel R (c7Nν ε ν)`. Hypotheses: `hsuppA`, the window's `r_j ≤ εR`, (S), and
`εR ≤ t18MesoRadius R (c7Nν ε ν)` (small `ε`; §L2 lists the first three only — without the fourth
another label's bump can reach the top annulus, see the report). -/
def T18F4UntouchedC7 (p : Parameters) : Prop :=
  ∀ (f : T18C4Lab p.d → Space p.d → ℝ) (Fof : Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (S0 : Finset (T18C4Lab p.d)) (ε ν R : ℝ),
    (∀ Z w, Fof Z w = ∑ i ∈ Z, f i w) →
    (∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i}) →
    (∀ i ∈ S0, t18c4radR i ≤ ε * R) →
    (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
      2 * t18MesoRadius R (c7Nν ε ν) + ε * R ≤ cubicalRadius (i.1 - i'.1)) →
    ε * R ≤ t18MesoRadius R (c7Nν ε ν) →
    ∀ Z ⊆ S0, ∀ i ∈ Z, ∀ l : ℤ, i.2.1 + 1 ≤ l → l < t18MesoLevel R (c7Nν ε ν) →
      ∀ w ∈ S15.annulusBox i.1 (4 * (64 : ℝ) ^ l) (4 * (64 : ℝ) ^ (l + 1)), Fof Z w = 0

/-- **Item 7a is proved** (deterministic). For `w` in the annulus at level `l`: the own bump lives in
`ρ < 2·r_i ≤ 2·64^l < 4·64^l ≤ ρ(w − z_i)`; another bump `j ∈ Z` lives in `ρ(w − z_j) < 2·r_j ≤ 2εR`, so
`ρ(z_i − z_j) < 4·64^{l+1} + 2εR ≤ t18MesoRadius + 2εR ≤ 2·t18MesoRadius + εR`, against (S). -/
theorem c7c_untouched_holds (p : Parameters) : T18F4UntouchedC7 p := by
  intro f Fof S0 ε ν R hF hsupp hrad hsep hmeso Z hZ i hi l hl1 hl2 w hw
  rw [hF]
  refine Finset.sum_eq_zero fun j hj => ?_
  by_contra hne
  have hsup : w ∈ tsupport (f j) := subset_tsupport _ (Function.mem_support.mpr hne)
  have hj2 : cubicalRadius (w - j.1) < 2 * (64 : ℝ) ^ (j.2.1 + 1) := (hsupp j hsup).2
  have hl0 : 0 < 4 * (64 : ℝ) ^ l := by positivity
  have hl1' : 0 < 4 * (64 : ℝ) ^ (l + 1) := by positivity
  obtain ⟨hwc, hwo⟩ := hw
  have hwc' : cubicalRadius (w - i.1) ≤ 4 * (64 : ℝ) ^ (l + 1) :=
    (t18pdc3a_mem_cbox_iff hl1'.le).mp hwc
  have hwo' : 4 * (64 : ℝ) ^ l ≤ cubicalRadius (w - i.1) := by
    by_contra h
    exact hwo ((t18sd_mem_obox_iff hl0).mpr (lt_of_not_ge h))
  have hmono : ∀ a b : ℤ, a ≤ b → (64 : ℝ) ^ a ≤ (64 : ℝ) ^ b := fun a b hab =>
    zpow_le_zpow_right₀ (by norm_num) hab
  by_cases hji : j = i
  · subst hji
    have h1 : (64 : ℝ) ^ (j.2.1 + 1) ≤ (64 : ℝ) ^ l := hmono _ _ hl1
    have h2 : 0 < (64 : ℝ) ^ l := by positivity
    linarith
  · have hjS := hZ hj
    have hiS := hZ hi
    have hsep' := hsep i hiS j hjS (Ne.symm hji)
    have htri := cubicalRadius_sub_le i.1 w j.1
    rw [cubicalRadius_sub_comm i.1 w] at htri
    have htop : (64 : ℝ) ^ (l + 1) ≤ (64 : ℝ) ^ t18MesoLevel R (c7Nν ε ν) := hmono _ _ (by omega)
    have hM : t18MesoRadius R (c7Nν ε ν) = 4 * (64 : ℝ) ^ t18MesoLevel R (c7Nν ε ν) := rfl
    have hrj : (64 : ℝ) ^ (j.2.1 + 1) ≤ ε * R := hrad j hjS
    linarith

/-! ## §4. O11C7 -/

/-- **O11C7** (QAUDIT-9 §K5 item 5, §K′3 item 7, §K″2 item 7, §L2): `T18F4O11G` with `(εc AHc ν)` in
front and `∃ Λspan > 0` bound before the profiles and `K` (§L2: `Λspan := AHc + 1`, `fb`-free); §L2's
(D) `εc/(1+εc) ≤ 64^{−(B₀+2)/(1−ν)}`; `hWork7` (`t18WorkC7`), the contract `T18C7CtrR`; the chain event
at the mesoscopic depth `c7Nν ε ν` in `Ex`; the output profiles `F_Z = Σ f_i` with `hsuppA` (what
`c7_untouched` reads); the C7 premise `t18c7Prem` (with (S), (C)); conclusion
`T18SurvivorSpanEventC7` (O12C7's span event at C7). -/
def T18F4O11C7 (p : Parameters) : Prop :=
  ∀ (εc AHc ν : ℝ), 0 < εc → 0 < ν → ν < 1 → ∃ Λspan : ℝ, 0 < Λspan ∧
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH aO : ℝ) (K : T18C7Consts) (Cw bw r₁ : ℝ)
    (N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ),
    Λspan ≤ K.Λ' →
    εc / (1 + εc) ≤ (64 : ℝ) ^ (-((B₀ + 2) / (1 - ν))) →
    (∀ ω z j, Work ω z j → t18WorkC7 p D E c aH aO K Θ ω z j) →
    (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1) →
    (∀ ε R, t18ExChainD p D c εc AHc (c7Nν ε ν) ε R ⊆ Ex ε R) →
    (∀ ε R e b m Z w, F ε R e b m Z w = ∑ i ∈ Z, f i w) →
    (∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i}) →
    T18SurvivorSpanEventC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ F σ θ εMax₀
      Θ Work G Lcap ρ Ex K
      (t18c7Prem p D E c pt₁ pt₂ hpt₁ hpt₂ C B₀ M J θ₀ grid k v₀ Θ Work G AUp aH aO K εc AHc ν Cw bw
        r₁ N profL wm a)

/-! ## §5. O13C7: the C7 core builder -/

/-- **The C7 core builder at every realization of `hlabCR`** (`T18PDc3cCoreBuilderFieldG` at C7,
§K5 item 7 / §K′3 item 9): for every antecedent of `hlabCR`, every central interval `[u, v]` in the
window band and every label set of a bin satisfying the premise `Prem`, a C7 survivor core
`S18SurvivorLabelCoreRWSPdC6` on exactly that set with the record's conjuncts (`L.z = t18c4zR`,
`L.rad = t18c4radR / 2`, `L.gm = 4`, `L.wm = 2·K.wm`, `aD ≤ L.a`, `(2 + L.gm)·L.radM ≤ L.Hsep`). -/
def T18PDc3cCoreBuilderFieldC7 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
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
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (K : T18C7Consts) (Prem : T18C7PremT p M J) : Prop :=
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
        (Lc'.gm = 4 ∧ Lc'.wm = 2 * K.wm) ∧ aD ≤ Lc'.a ∧ (2 + Lc'.gm) * Lc'.radM ≤ Lc'.Hsep

/-- **O13C7** (QAUDIT-9 §K5 item 7, §K′3 item 9, §K″2 item 9): `T18F4O13G` with `K : T18C7Consts`,
`aO` and `haO : a ≤ aO`, `ν` for `N₀` (and D3a's `n := c7Nν ε ν` inside the premise), `hsuppA` for
`hsupp`, the terminal premise `hterm` over the mesoscopic depth, the C7 harms input
`T18HarmsInputC7` (O5C7), the C7 span input `T18DiscountedSpanInputC7` (O12C7) at the C7 premise,
`hWork7`, `T18C7CtrR`; conclusion the C7 builder field. -/
def T18F4O13C7 (p : Parameters) : Prop :=
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (hcpos : ∀ R, 0 < R → 0 < c R) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (hband₁ : ∀ R, 0 < R → ∀ q, cubicalRadius (pt₁ R q) ≤ 5 * R / 4) (hband₂ : ∀ R, 0 < R → ∀ q, 7 * R / 4 ≤ cubicalRadius (pt₂ R q)) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d)) (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d)) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH aO : ℝ) (K : T18C7Consts) (εc AHc ν : ℝ) (Cw bw r₁ : ℝ) (N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) (ρc fb bl Arest₀ inact₀ H₀ ArestL inactL : ℝ) (hεw : ∀ ε ∈ Ioo 0 εMax₀, wm * ε ≤ 1 / 16) (hε48 : ∀ ε ∈ Ioo 0 εMax₀, 48 * ε ≤ 1) (hwin : ∀ ε ∈ Ioo 0 εMax₀, (2 + 2 * ρc) * ε ≤ r₁ / bw ^ N ε) (hk : 1 ≤ k) (ha : 0 < a) (haD : aD ≤ a) (haH : a ≤ aH) (haO : a ≤ aO) (hC : 0 < C) (hθb : ∀ b, θb b = a / 2 * k * assemblyQ b) (hρc2 : 2 ≤ ρc) (hρcw : ρc ≤ wm) (hH₀ : 1 ≤ H₀) (hArest0 : 0 ≤ Arest₀) (hArestH : Arest₀ ≤ H₀) (hinact0 : 0 ≤ inact₀) (hinactH : inact₀ ≤ H₀) (hinact : inact₀ < C * (a / 2) / 16) (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)) * k) (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H₀))) (hfb : ∀ i z, |f i z| ≤ fb) (hF : ∀ ε R e b m Z z, F ε R e b m Z z = ∑ i ∈ Z, f i z) (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i}) (hUsub : ∀ i, U i ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hΘw : ∀ i w, (t18c4Θ Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w)) (hΘUi : ∀ i, (t18c4Θ Θ i).base.Ui ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hΘU : ∀ i, (t18c4Θ Θ i).base.U ⊆ U i) (hΘc1 : ∀ i, (t18c4Θ Θ i).base.c1 ≤ c₁) (hΘf : ∀ i x, (t18c4Θ Θ i).base.f x ≤ 0 → f i x ≤ 0) (hΘa : ∀ i, 0 ≤ (t18c4Θ Θ i).base.a ∧ (t18c4Θ Θ i).base.a ≤ aH * c (t18c4radR i)) (hbl : 0 ≤ bl) (hbA : ∀ b, bA b ≤ bl * assemblyQ b) (hΘb : ∀ i, bl * c (t18c4radR i) ≤ (t18c4Θ Θ i).base.b) (hΘW : ∀ i, IsOpen (t18c4Θ Θ i).base.W ∧
      (t18c4Θ Θ i).base.W ⊆ {w | cubicalRadius (w - t18c4zR i) < ρc * t18c4radR i}) (hposW : ∀ i w, 0 < f i w → w ∈ (t18c4Θ Θ i).base.W) (hΘbuf : ∀ i m, (t18c4Θ Θ i).base.buffers m ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hinactL : 0 ≤ inactL ∧ inactL ≤ inact₀) (hArestL : 0 ≤ ArestL ∧ ArestL ≤ Arest₀) (hΘrI : ∀ i, (t18c4Θ Θ i).base.rInactive ≤ ENNReal.ofReal (inactL * c (t18c4radR i))) (hΘrG : ∀ i, (t18c4Θ Θ i).base.rGeneral ≤ ENNReal.ofReal (ArestL * c (t18c4radR i))) (hterm : ∀ ε ∈ Ioo 0 εMax₀, ∀ R, 0 < R → ∀ e b, ∀ i ∈ grid ε R e b,
      (εc / (1 + εc)) ^ (t18MesoLevel R (c7Nν ε ν) - (i.2.1 + 1)).toNat *
        (AUp + 2 * s18RecEta B₀ C ε) ≤ ε ^ B₀ / 2) (hharmsIn : T18HarmsInputC7 p D c K Θ) (hspanIn : T18DiscountedSpanInputC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f F σ θ
      εMax₀ Θ Work G Lcap ρ Ex (t18c7Prem p D E c pt₁ pt₂ hpt₁ hpt₂ C B₀ M J θ₀ grid k v₀ Θ Work G AUp aH aO K
        εc AHc ν Cw bw r₁ N profL wm a)) (hWork7 : ∀ ω z j, Work ω z j → t18WorkC7 p D E c aH aO K Θ ω z j) (hctr : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1),
    T18PDc3cCoreBuilderFieldC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f U F σ
      r k θ v₀ κ θb bA c₁ εMax₀ aD Work G Lcap ρ Ex K
      (t18c7Prem p D E c pt₁ pt₂ hpt₁ hpt₂ C B₀ M J θ₀ grid k v₀ Θ Work G AUp aH aO K εc AHc ν Cw bw r₁
        N profL wm a)

/-! ## §6. O14C7: the ledger clause over event 7 -/

open Classical in
/-- **O14C7** (QAUDIT-9 §K5 item 8): `t18pdd_hlabLCV_E4` (`T18LedgerC4.lean:585`, proved for one radius)
re-elaborated at C7: the ledger geometry at radius `4·radR i` (`wm_L = K.wm/4` in the instance, so the
separation `wm_L·(4r_i + 4r_j) = K.wm·(r_i + r_j)`; `hyfar3` at `12·radR i`), the bumps in the signed
band (`hsuppA`), the label budgets `A`, `rGeneral` at the certificate radius `radR`, and the counted
outputs those of **event 7** (crossing at `4·radR`, certificate and span at `radR`). The ledger core
`S18LedgerLabelCoreWV` and its `E h` restoration are unchanged: as in `t18pdd_hlabLCV_E4`, the
transport factor `e^{ξ fb}` is absorbed by `Arest` (`hrGA`), which the record does not constrain. -/
def T18F4O14C7 (p : Parameters) : Prop :=
  ∀ (D E : Rule p) (c : ℝ → ℝ) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C : ℝ)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
    (c₁ bl Arest H₀ εMax₀ : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (aD : ℝ),
    (∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p D) →
    (∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p E) →
    (∀ R : ℝ, ∀ hR : 0 < R, ∀ e : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) < ⊤) →
    (∀ R, 0 < R → 0 < c R) → (∀ r, 0 ≤ c r) →
    ∀ (gm wm : ℝ), 2 ≤ gm → gm ≤ wm →
    (∀ i, 0 < radR i) →
    (∀ i, tsupport (f i) ⊆ {w | radR i < cubicalRadius (w - zR i) ∧
      cubicalRadius (w - zR i) < 2 * radR i}) →
    (∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ j ∈ grid ε R e b, i ≠ j →
      wm * (4 * radR i + 4 * radR j) < cubicalRadius (zR i - zR j)) →
    (∀ j, U j ⊆ s18CBall (zR j) (wm * (4 * radR j))) →
    (∀ ε R e b, ∀ i ∈ grid ε R e b, R / 4 + wm * (4 * radR i) ≤ cubicalRadius (zR i - 0)) →
    (∀ ε R e b, ∀ i ∈ grid ε R e b, cubicalRadius (zR i - 0) + wm * (4 * radR i) ≤ 4 * R) →
    (∀ ε R e b, ∀ i ∈ grid ε R e b, wm * (4 * radR i) < cubicalRadius (pt₁ R e.1 - zR i)) →
    (∀ ε R e b, ∀ i ∈ grid ε R e b, wm * (4 * radR i) < cubicalRadius (pt₂ R e.2 - zR i)) →
    (∀ ε R e b, ∀ i ∈ grid ε R e b, 3 * (4 * radR i) ≤ cubicalRadius (pt₂ R e.2 - zR i)) →
    (∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ u : Space p.d, ‖u‖ = 1 →
      f i ((0 : Space p.d) + R • u) = 0) →
    (∀ ε R e b m Z w, F ε R e b m Z w = ∑ i ∈ Z, f i w) →
    (∀ b, bl * assemblyQ b ≤ bA b) →
    (∀ i, IsOpen (Θ i).base.W) →
    (∀ i, (Θ i).base.W ⊆ s18CBall (zR i) (wm * (4 * radR i))) →
    (∀ i, (Θ i).base.B ⊆ s18CBall (zR i) (wm * (4 * radR i))) →
    (∀ i k, (Θ i).base.buffers k ⊆ (Θ i).base.B) →
    (∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ k,
      (Θ i).base.buffers k ⊆ cappedConstraint (0 : Space p.d) R) →
    (∀ i k, ∀ w ∈ (Θ i).base.buffers k, f i w ≤ 0) →
    (∀ i w, 0 < f i w → w ∈ (Θ i).base.W) →
    (∀ i w, (Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w)) →
    (∀ i w, (Θ i).base.f w ≤ 0 → f i w ≤ 0) →
    ∀ (fb : ℝ), (∀ i w, -fb ≤ f i w) →
    ∀ (Λ' : ℝ), 0 ≤ Λ' → (∀ i, Λ' * c (radR i) ≤ (Θ i).base.A) →
    ∀ (rGL : ℝ), 0 ≤ rGL →
    (∀ i, (Θ i).base.rGeneral ≤ ENNReal.ofReal (rGL * c (radR i))) →
    Real.exp (p.ξ.1 * fb) * rGL ≤ Arest →
    (∀ i j, i ≠ j → ∀ (k : ℕ) (j' : Fin k), U j ⊆ (Θ i).base.other k j') →
    0 < AUp → 0 < aD →
    (∀ ε ∈ Ioo 0 εMax₀, (AUp + 2 * s18RecEta B₀ C ε) / aD ≤ H₀) →
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
      S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        i11FullOutputEvent7 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR (fun i => 4 * radR i) aD (assemblyQ b)
          (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W))
      Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c)

/-! ## §7. The recount, the assembly, the gate -/

/-- **Field 4's recount at C7** (QAUDIT-9 §K′3 with §K″2 and §L): every item of the list, proved ones
included — the input of the assembly O16C7. Item 0 (the core retype) is the structure
`S18SurvivorLabelCoreRWSPdC6` with its bridge `.toRWF` (C7-Core), not a `Prop`. -/
structure T18F4RecountC7 (p : Parameters) : Prop where
  /-- O0-Prof — the D/E profile bridge (proved: `c7r_profileBridge_holds`). -/
  o0prof : T18F4ProfileBridgeC7 p
  /-- O1C7 — Lemma 13.28 at the single `η` (open; with O1-Box-σ). -/
  o1 : T18F4O1C7 p
  /-- O1C7-X — the two charged shells' crossing marginals at the record's profile (proved from
  O0-Prof: `c7r_crossE_of_bridge`). -/
  o1x : T18F4CrossC7E p
  /-- O3C7 — locality of `t18WorkC7` (proved: `o3c7_holds`). -/
  o3 : T18F4O3C7 p
  /-- O4 — the union lemma (proved: `t18F4_o4`). -/
  o4 : T18F4O4 p
  /-- O5C7 — the C7 harms input (proved: `o5c7_F4O5C7_holds`). -/
  o5 : T18F4O5C7 p
  /-- O6C7r — W-fb, §L1's corrected form (proved: `o6c7r_holds`). -/
  o6 : T18F4O6C7rL p
  /-- Item 7a — `c7_untouched` (proved here: `c7c_untouched_holds`). -/
  o7a : T18F4UntouchedC7 p
  /-- O9-ν — the chain bound at the mesoscopic depth (proved: `o9nu_holds`). -/
  o9nu : T18F4O9NuC7 p
  /-- O9-Pt — Lemma 13.14 at every point (open). -/
  o9pt : T18F4O9PtC7 p
  /-- O11C7 — the survivor's outputs in the span event (open). -/
  o11 : T18F4O11C7 p
  /-- O12C7 — the C7 core's span fields (proved: `t18F4_o12C7`). -/
  o12 : T18F4O12C7 p
  /-- O13C7 — the C7 core builder (open). -/
  o13 : T18F4O13C7 p
  /-- O14C7 — the ledger clause over event 7 (open). -/
  o14 : T18F4O14C7 p
  /-- O15 — `hEx`'s macro member (proved: `o15ex_o15`). -/
  o15 : T18F4O15 p
  /-- O16, first half — null-measurability of the span event (proved: `o16_spanClauseNullMeas_holds`). -/
  spanM : S18SpanClauseNullMeas p

/-- **O16C7, the assembly** (QAUDIT-9 §K′3 item 11, §K″2 item 11): from the recount, the C7 record data
at T1's collar menus. -/
def T18F4O16C7 (p : Parameters) : Prop :=
  0 < Q p → T18F4RecountC7 p → T12F4RecordDataC7 p

/-- **Field 4's gate at C7**: exactly the items of §K′3 / §K″2 still open in Lean (the proved ones are
discharged in `T18F4ObligationsC7.recount`). -/
structure T18F4ObligationsC7 (p : Parameters) : Prop where
  /-- O1C7 (`T18F4O1C7`, with O1-Box-σ). -/
  o1 : T18F4O1C7 p
  /-- O9-Pt (`T18F4O9PtC7`). -/
  o9pt : T18F4O9PtC7 p
  /-- O11C7 (`T18F4O11C7`). -/
  o11 : T18F4O11C7 p
  /-- O13C7 (`T18F4O13C7`). -/
  o13 : T18F4O13C7 p
  /-- O14C7 (`T18F4O14C7`). -/
  o14 : T18F4O14C7 p
  /-- O16C7, the assembly (`T18F4O16C7`). -/
  o16 : T18F4O16C7 p

/-- **The recount from the gate**: O0-Prof, O1C7-X, O3C7, O4, O5C7, O6C7r, item 7a, O9-ν, O12C7, O15 and
O16's measurability are proved. -/
theorem T18F4ObligationsC7.recount {p : Parameters} (h : T18F4ObligationsC7 p) : T18F4RecountC7 p :=
  ⟨c7r_profileBridge_holds p, h.o1, c7r_crossE_of_bridge p (c7r_profileBridge_holds p), o3c7_holds p,
    t18F4_o4 p, o5c7_F4O5C7_holds p, o6c7r_holds p, c7c_untouched_holds p, o9nu_holds p, h.o9pt, h.o11,
    t18F4_o12C7 p, h.o13, h.o14, o15ex_o15 p, o16_spanClauseNullMeas_holds p⟩

/-- **Field 4 from its C7 gate.** -/
theorem s18_asm5PairPredecessorField_of_obligationsC7 (p : Parameters) (hQ : 0 < Q p)
    (h : T18F4ObligationsC7 p) : S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_recordDataC7 p hQ (o16_spanClauseNullMeas_holds p)
    (h.o16 hQ h.recount)

end

end PositiveQMetric

#print axioms PositiveQMetric.c7c_untouched_holds
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_recordDataC7
#print axioms PositiveQMetric.T18F4ObligationsC7.recount
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_obligationsC7
