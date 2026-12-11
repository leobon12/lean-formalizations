import PositiveQMetric.S18.C7CoreObligations
import PositiveQMetric.S18.O14C7
/-!
# O16C7 (1/n): the C7 record with the C7 ledger core (QAUDIT-9 §K″2 item 6b; O14C7, 81ef88857)

The landed C7 record `S18PairPredecessorDataRPdC7` (`C7CoreRecord.lean`) types its ledger clause
`hlabLCV` with the C5 ledger core `S18LedgerLabelCoreWV` (restoration in `E h`, the factor `e^{ξ fb}`
transported). O14C7 proved the ledger clause for the C7 ledger core `S18LedgerLabelCoreWVC7`
(restoration at the evaluated field `E (h + F_Z)`, O6C7r's `S18HoblC7r`, no `e^{ξ fb}`). This file
switches the record to that core:

* `S18PairPredecessorDataRPdC7b` — `S18PairPredecessorDataRPdC7` with `hlabLCV` over
  `S18LedgerLabelCoreWVC7` (every other field verbatim);
* `s18_hgeomL_of_coreWVg7b` — the ledger inputs from it (`.toCoreV`, `.data`, `.inputs` of the C7
  core have the hypotheses of the WV/V originals);
* `i11_suppressionPredecessors_of_coresC7b`, `s18_asm5PairPredecessorField_of_pathMenusPdC7b` —
  the C7 predecessors and field theorem on the switched record (mechanical copies);
* `T12F4RecordDataC7b` and `s18_asm5PairPredecessorField_of_recordDataC7b`.
-/

noncomputable section

namespace PositiveQMetric

section
open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

open Classical in
/-- **C7 copy of `s18_hgeomL_of_coreWVg5` (event 7). R8-F4Final: the record's ledger clause gives the ledger inputs** over the counted outputs'
labels (`s18_hlabL_of_coreWVg` with `labels := fam.biUnion id` and event 4; the cores' `hfamEv` is
read off event 4 ⊆ event 2). -/
theorem s18_hgeomL_of_coreWVg7b (p : Parameters) {D E : Rule p}
    (hgDae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p D)
    (hgEae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p E)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {C : ℝ} (hC : 0 < C)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ κ : ℝ)
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hArest : 0 ≤ Arest) (εMax₀ : ℝ)
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (AUp : ℝ) (zR : Lab → Space p.d) (radR radX : Lab → ℝ) (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        i11FullOutputEvent7 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR radX aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W))
      Nonempty (S18LedgerLabelCoreWVC7 p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c)) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (I11LedgerInputs p D E (Sel R e)
        (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        ((((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent7 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR radX aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W)).biUnion id)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent7 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR radX aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀) := by
  intro Sel hSel ε hε R hR hdens e he b hb m hm
  filter_upwards [hlabLCV Sel hSel ε hε R hR hdens e he b hb m hm, hgDae,
    hgEae, hup.2] with ω hL hgD hgE hcomp
  obtain ⟨L₀⟩ := hL
  have hev : ∀ Z ∈ ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
      i11FullOutputEvent7 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
        ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
        (AUp + 2 * s18RecEta B₀ C ε) zR radR radX aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W)),
      addFun ω (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z (F ε R e b m Z)
        (cappedConstraint 0 R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b)
        (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)) :=
    fun Z hZ => (Finset.mem_filter.mp hZ).2.1.1.1.1
  obtain ⟨L⟩ := L₀.toCoreV hgD (hxy ε hε R hR e he)
    (fun g hg => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g hg) hev
  obtain ⟨Ld⟩ := L.data hgD hgE (hcomp ·) (hxy ε hε R hR e he)
    (fun g hg => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g hg) hC.le hc₁ hArest
    (Real.rpow_nonneg hε.1.le _) (hθb b) (hc R) hev
  exact Ld.inputs



open Classical in
/-- **C7-Core: field 4's per-pair record at C7** (QAUDIT-9 §K2, §K′1, §L2). `S18PairPredecessorDataRPdC5`
with: `hsuppA` (each bump supported in the signed band `radR < ρ < 2·radR`) for `hsuppR`; the label
constants `K : T18C7Consts` and the adopted contract `hΘ : T18C7CtrR …`; §L2's exponent `ν ∈ (0, 1)`;
`hlabCR` over the C7 survivor core `S18SurvivorLabelCoreRWSPdC6` with `L.z = zR`, `L.rad = radR / 2`,
`L.gm = 4`, `L.wm = 2·K.wm` (so contacts on `ρ = 2r`, far gaps beyond `4r`, outer shell `[4r, 8r]`);
`hlabLCV` over the counted outputs of event 7 (crossing at `4·radR`, certificates and span at `radR`),
with the ledger core `S18LedgerLabelCoreWV` unchanged. Every other field verbatim. -/
inductive S18PairPredecessorDataRPdC7b (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ b₂ : ℝ) : Prop where
  | intro
      (C : ℝ)
      (hCdef : C = i11Upper p D E)
      (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
      (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
      (B₀ : ℝ)
      (hB₀ : 0 ≤ B₀)
      (Lab : Type)
      [decLab : DecidableEq Lab]
      (nc : ℕ)
      (J : ℕ)
      (θ₀ : ℝ)
      (H : ℝ)
      (hθ₀ : 0 ≤ θ₀)
      (hH : 1 ≤ H)
      (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
      (f : Lab → Space p.d → ℝ)
      (hf : ∀ i, Continuous (f i))
      (U : Lab → Set (Space p.d))
      (hUo : ∀ j, IsOpen (U j))
      (hUb : ∀ j, Bornology.IsBounded (U j))
      (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space p.d, ℝ))
      (M : ℝ)
      (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
      (σ : ℤ)
      (r : ℕ)
      (k : ℕ)
      (hk : 1 ≤ k)
      (θ : ℝ)
      (v₀ : ℝ)
      (α : ℝ)
      (κ : ℝ)
      (hθ : θ < 3 / 4)
      (hv₀ : 0 < v₀)
      (hv₀1 : v₀ ≤ 1)
      (hα0 : 0 < α)
      (hα1 : α < 1)
      (hκ : 0 ≤ κ)
      (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
      (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
      (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
      (θb : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (hθb : ∀ b, 0 ≤ θb b)
      (c₁ : ℝ)
      (bl : ℝ)
      (Arest : ℝ)
      (H₀ : ℝ)
      (hc₁ : 0 ≤ c₁)
      (hCc : c₁ < C)
      (hbl : 0 < bl)
      (hArest : 0 ≤ Arest)
      (εMax₀ : ℝ)
      (hεMax₀ : 0 < εMax₀)
      (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
      (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
      (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
      -- R-D4(0): additive record data
      (zR : Lab → Space p.d)
      (radR : Lab → ℝ)
      (hradR : ∀ i, 0 < radR i)
      -- every label's bump lives inside the inner hole of its own middle shell
      (hsuppA : ∀ i, tsupport (f i) ⊆
        {w | radR i < cubicalRadius (w - zR i) ∧ cubicalRadius (w - zR i) < 2 * radR i})
      -- §I1/§I2: the label constants and the strengthened contract (replaces `ρc Hm αm βm hΘ`)
      (K : T18C7Consts)
      (Θ : Lab → T18PDc3bArmData p.d)
      (hΘ : ∀ i, T18C7CtrR p.ξ.1 c K (Θ i) (zR i) (radR i) (f i) (U i) c₁)
      -- unchanged: the certificates are null-measurable
      (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p))
      (aD : ℝ)
      (haD : 0 < aD)
      -- §I1: the crossing charge is at most the insertion charge the contract certifies
      (haDK : aD ≤ K.a')
      -- QAUDIT-9 §L2 (ruling Q65): the mesoscopic exponent (the assembly reads `c7Nν ε ν`)
      (ν : ℝ)
      (hν : 0 < ν ∧ ν < 1)
      -- D4-LedgerC4 repairs (orchestrator addendum 04:22): (v) the bin universe is `wm`-separated
      (hsep : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ j ∈ grid ε R e b, i ≠ j →
        K.wm * (radR i + radR j) < cubicalRadius (zR i - zR j))
      -- (ii) every bump of the bin universe vanishes on the macro sphere `∂B(0, R)`
      (hvanR : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ u : Space p.d, ‖u‖ = 1 →
        f i ((0 : Space p.d) + R • u) = 0)
      -- (vi) the menu points lie in the open shell `R/4 < ρ < 4R` (for Corollary 12.12's `hfinae`)
      (hptS : ∀ R, 0 < R → ∀ q,
        (R / 4 < cubicalRadius (pt₁ R q - 0) ∧ cubicalRadius (pt₁ R q - 0) < 4 * R) ∧
        (R / 4 < cubicalRadius (pt₂ R q - 0) ∧ cubicalRadius (pt₂ R q - 0) < 4 * R))
      (Work : Distribution p.d → Space p.d → ℤ → Prop)
      (G : Set ℤ)
      (Lcap : ℝ)
      (ρ : ℝ)
      (Ex : ℝ → ℝ → Set (Distribution p.d))
      (hbadW : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) ≤ pUp / 48)
      (hEx : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48)
      (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R → ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂ (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R, ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R → ω ∈ s18GoodSet p D E C → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) → ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) + ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) → ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ L : S18SurvivorLabelCoreRWSPdC6 p D E ω R k r (assemblyQ b) f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)), L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          -- R-D4(2): the four additive conjuncts
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i / 2)
          ∧ (L.gm = 4 ∧ L.wm = 2 * K.wm)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep
          -- R8 repair 1: the span clause of event 4 at the survivor's outputs (O11's conclusion)
          ∧ (∀ Z ⊆ L.S0, ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
              (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
              ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R zR radR K.Λ' (assemblyQ b) (fun i => (Θ i).base.W)))
      -- R-D4(1): the ledger clause over the counted outputs' labels, event 3
      (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
        S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
        let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
          i11FullOutputEvent7 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
            ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR (fun i => 4 * radR i) aD (assemblyQ b) (t18Cert D E zR radR Θ) K.Λ' (fun i => (Θ i).base.W))
        Nonempty (S18LedgerLabelCoreWVC7 p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
          ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
          (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
          (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c))
      : S18PairPredecessorDataRPdC7b p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ b₂

open Classical in
/-- **C7: IF-11's predecessors at one threshold `b₂`** (`i11_suppressionPredecessors_of_coresFLSgPdC5` with the C7 core, `hsuppA`, event 7) from the record's two clauses with
R-D4 (`hlabCR` with the four conjuncts, `hlabLCV` over the counted outputs' labels in event 4). -/
theorem i11_suppressionPredecessors_of_coresC7b (p : Parameters)
    {D E : Rule p} (hgDae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p D)
    (hgEae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p E)
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {C AUp pUp ARev pRev : ℝ} (hCdef : C = i11Upper p D E)
    (hAUp : 0 < AUp) (hpUp : 0 < pUp)
    -- Corollary 13.9 for `(D, E)`
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀)
    (hup₀ : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀)
    (hnd : ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ⊤)
    -- SV-18.3: menus at the two collars, at every mesh `δ < δ₀`
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (U₁ U₂ : ℝ → Set (Space p.d)) (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀)
    (hB₀ : 0 ≤ B₀)
    (hWm₁ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hWm₂ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    -- the label universe: bins, grids, profiles, activity regions
    (Lab : Type) [DecidableEq Lab] (nc J : ℕ) {θ₀ H : ℝ} (hθ₀ : 0 ≤ θ₀) (hH : 1 ≤ H)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ)) {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    -- counting constants (SV-18.22, `exists_assembly_constants`)
    (Gprof : Set ℤ) (σ : ℤ) (r k : ℕ) (hk : 1 ≤ k) {θ v₀ α κ : ℝ} (hθ : θ < 3 / 4)
    (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    -- event and ledger constants
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hbl : 0 < bl) (hArest : 0 ≤ Arest)
    -- smallness of `ε`
    {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    -- §I's data and the one named hypothesis
    (hspanM : S18SpanClauseNullMeas p)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (hradR : ∀ i, 0 < radR i) (aD : ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p))
    (hsuppA : ∀ i, tsupport (f i) ⊆
      {w | radR i < cubicalRadius (w - zR i) ∧ cubicalRadius (w - zR i) < 2 * radR i})
    (K : T18C7Consts)
    -- the label system: its failure event, the survivor side's a.s. set, and its two clauses
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWSPdC6 p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i / 2)
          ∧ (L.gm = 4 ∧ L.wm = 2 * K.wm)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep
          -- R8 repair 1: the span clause of event 4 at the survivor's outputs (O11's conclusion)
          ∧ (∀ Z ⊆ L.S0, ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
              (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
              ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R zR radR Λ' (assemblyQ b) (fun i => (Θ i).base.W)))
    (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        i11FullOutputEvent7 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR (fun i => 4 * radR i) aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W))
      Nonempty (S18LedgerLabelCoreWVC7 p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c))
    (b₂ : ℝ)
    (htransport : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ Gprof) :
    ∃ ι β L : Type, S18SuppressionPredecessors ι β L (i11Law p) id
      (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h)
      (i11Upper p D E) AUp pUp ARev pRev b₂ := by
  subst hCdef
  obtain ⟨hcpos, hcC, hae, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup₀ hnd
  have hCpos : 0 < i11Upper p D E := lt_of_lt_of_le hcpos hcC
  have hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) (i11Upper p D E) :=
    ⟨hcpos.le.trans hcC, hae.mono fun ω h x y => (h x y).2⟩
  have hAUp' := hAUp
  obtain ⟨X, hG, hσ⟩ := s18_sceneRecordAVisGE_canonical7 p hD hDpre hE hEpre c hCpos hpUp hup pt₁ pt₂
    hpt₁ hpt₂ U₁ U₂ hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁ hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U
    hUo hUb F hF Gprof σ r k hk hθ hv₀ hv₀1 hα0 hα1 hκ hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest
    hεMax₀ hεsmall hgrid hxy hspanM zR radR (fun i => 4 * radR i) hradR aD Θ Λ' hCertM badL hbadL
    (fun _ _ => s18GoodSet p D E (i11Upper p D E))
    (fun _ _ _ _ => s18GoodSet_ae_of_good p hgDae hgEae hup)
    (s18_hsurvL_of_coreC7 p c hc hCpos pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f hf U F Gprof r
      k θ v₀ κ θb bA c₁ εMax₀ badL hxy AUp zR radR hsuppA K aD Θ Λ' hlabCR)
    (s18_hgeomL_of_coreWVg7b p hgDae hgEae c hc hCpos hup pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f U
      F Gprof r k θ κ θb bA hθb hc₁ hArest εMax₀ hxy AUp zR radR (fun i => 4 * radR i) aD Θ Λ' hlabLCV)
  exact ⟨X.G₁ × X.G₂, ℕ × Fin X.nc × Fin X.J × ℕ, Finset X.Lab,
    X.predecessors (i11_two_le_dim p) (i11_isNormalizedLGF_id p) measurable_id
      (fun R h => mul_nonneg (hc R) (Real.exp_pos _).le) hCpos hAUp'
      (by rw [hG, hσ]; exact htransport)⟩

open Classical in
/-- **C7-Core: the field `pairPredecessors` from the C7 record** (`S18PairPredecessorDataRPdC7b`; as the C5 theorem) — the binders of
`s18_asm5PairPredecessorField_of_pathMenusPdC4` with `hdata` producing `S18PairPredecessorDataRPdC7b`,
the crossing measurability discharged (`s18ShiftedCrossingNullMeas_holds`), and the one named
hypothesis `hspanM : S18SpanClauseNullMeas p` (null-measurability of event 4's span clause). -/
theorem s18_asm5PairPredecessorField_of_pathMenusPdC7b (p : Parameters)
    (hspanM : S18SpanClauseNullMeas p)
    (hB : I13CanonicalBoundedBallsInput p) (hcor : S18PairCor139Input p)
    (pt₁ pt₂ : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d)
    (U₁ U₂ : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d))
    (hmenu : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      S08CollarGeodesicMenuInput p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c))
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
          S18MenuOutputG p D c AUp pUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ →
          ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
          S18PairPredecessorDataRPdC7b p D E c AUp pUp ARev pRev (pt₁ D c) (pt₂ D c) (U₁ D c)
            (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂) :
    S01.ASM5PairPredecessorField p := by
  intro D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  obtain ⟨c₀, C₀, hc₀, hlow, hup₀, hnd⟩ := hcor D E hD hDpre hE hEpre
  obtain ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X⟩ :=
    hdata D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  have hAUp : 0 < AUp := hA₀.trans_le h1
  obtain ⟨nrm₁, nrm₂, Bn, hBn, hBn₁, hBn₂, hin₁, hin₂⟩ :=
    hmenu D E hD hDpre hE hEpre c hc hprof AUp hAUp
  obtain ⟨Wm₁, Wm₂, Cm, K₀, δ₀, hM⟩ :=
    s18_recordMenus_of_geoMesh p D c AUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) nrm₁ nrm₂ hBn
      hBn₁ hBn₂ hin₁ hin₂ h2
  refine ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, ?_⟩
  intro b₂ hb1 hb2 hb3
  obtain ⟨C, hCdef, hpt₁, hpt₂, hU₁, hU₂, B₀, hB₀, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, zR, radR, hradR, hsuppA, K, Θ, hΘ, hCertM, aD, haD, haDK, -, -, -, -, -,
    Work, G, Lcap, ρ, Ex, hbadW, hEx, hlabCR, hlabLCV⟩ :=
    X Wm₁ Wm₂ Cm K₀ δ₀ hM b₂ hb1 hb2 hb3
  obtain ⟨hCm, hδ₀, hWm₁, hWm₂, hacc₁, hacc₂⟩ := hM
  have hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real
      (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) ≤ pUp / 24 := by
    intro ε hε R hR
    have h1 := hbadW ε hε R hR
    have h2 := hEx ε hε R hR
    calc (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R)
        ≤ (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) +
            (i11Law p).real (Ex ε R) := measureReal_union_le _ _
      _ ≤ pUp / 24 := by linarith
  exact
    i11_suppressionPredecessors_of_coresC7b p (s18GoodField_ae_of_balls p hB hD hDpre)
      (s18GoodField_ae_of_balls p hB hE hEpre) hD hDpre hE hEpre c hc hCdef hAUp h2 hc₀ hlow
      hup₀ hnd (pt₁ D c) (pt₂ D c) hpt₁ hpt₂ (U₁ D c) (U₂ D c) hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁
      hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U hUo hUb F hF (t18pdaProfLevels p D E c ARev pRev σ) σ r k hk hθ hv₀ hv₀1 hα0 hα1
      hκ hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest hεMax₀ hεsmall hgrid hxy
      hspanM zR radR hradR aD Θ K.Λ' hCertM hsuppA K
      (fun ε R => t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) hbadL
      hlabCR hlabLCV b₂ (t18pda_htransport p D E c ARev pRev σ b₂ hb1 hb2 hb3)




/-- **Field 4's C7 record data at T1's collar menus, C7 ledger core** (`T12F4RecordDataC7` with
`S18PairPredecessorDataRPdC7b`). -/
def T12F4RecordDataC7b (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
    ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
    ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
      pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
        S18MenuOutputG p D c AUp pUp (t08gaPt₁ p D c) (t08gaPt₂ p D c) (t08gaU₁ p D c)
          (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ →
        ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
        S18PairPredecessorDataRPdC7b p D E c AUp pUp ARev pRev (t08gaPt₁ p D c) (t08gaPt₂ p D c)
          (t08gaU₁ p D c) (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂

/-- **The field `pairPredecessors` from the switched C7 record data**. -/
theorem s18_asm5PairPredecessorField_of_recordDataC7b (p : Parameters) (hQ : 0 < Q p)
    (hspanM : S18SpanClauseNullMeas p) (h : T12F4RecordDataC7b p) :
    S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_pathMenusPdC7b p hspanM
    (I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ))
    (S15.t13acm_pairCor139A p (t18pdbc_xferA p hQ) (s09_uniformEstimates_holds p hQ))
    (t08gaPt₁ p) (t08gaPt₂ p) (t08gaU₁ p) (t08gaU₂ p) (t08ga_hmenu p hQ) h

end

end PositiveQMetric

#print axioms PositiveQMetric.s18_hgeomL_of_coreWVg7b
#print axioms PositiveQMetric.i11_suppressionPredecessors_of_coresC7b
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_pathMenusPdC7b
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_recordDataC7b
