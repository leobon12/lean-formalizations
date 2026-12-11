import PositiveQMetric.S18.GeoTransfer
import PositiveQMetric.S18.PathRecord

/-!
# The scene record with access at geodesic (two-sided) contacts

Copies of `S18SceneDataSwAVisP` (+ `.predecessors`), `i11_suppressionPredecessors_of_scenes_swaVisP`,
`s18RecBadP` (+ `_le`, `_good`) and `s18_sceneRecordAVisP_canonical` (suffix `G`) with the access
events at `S08GeodesicContact` points (T08-PA).
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

section
open Set MeasureTheory
open HigherDimLQGMetric
open scoped _root_.ENNReal

open Classical in
/-- `S18SceneDataSwAVis` with `hgood`'s access clauses at geodesic (two-sided) contacts. -/
structure S18SceneDataSwAVisG {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → Distribution d) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ)
    (C AUp pUp : ℝ) where
  /-- SV-18.3 menu index types and label type. -/
  G₁ : Type
  G₂ : Type
  Lab : Type
  [decLab : DecidableEq Lab]
  W₁ : ℝ → Finset G₁
  W₂ : ℝ → Finset G₂
  pt₁ : ℝ → G₁ → Space d
  pt₂ : ℝ → G₂ → Space d
  U₁ : ℝ → Set (Space d)
  U₂ : ℝ → Set (Space d)
  hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space d) R
  hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space d) R
  Cm : ℝ
  K₀ : ℝ
  δ₀ : ℝ
  B₀ : ℝ
  hCm : 0 ≤ Cm
  hδ₀ : 0 < δ₀
  hB₀ : 0 ≤ B₀
  hW₁ : ∀ δ ∈ Ioo 0 δ₀, ((W₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀)
  hW₂ : ∀ δ ∈ Ioo 0 δ₀, ((W₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀)
  /-- SV-18.14 accuracy and access cost. -/
  δacc : ℝ → ℝ
  η : ℝ → ℝ
  hη : ∀ ε, 0 ≤ η ε
  εMax₀ : ℝ
  hεMax₀ : 0 < εMax₀
  hδacc : ∀ ε ∈ Ioo 0 εMax₀, 0 < δacc ε ∧ δacc ε ≤ C * AUp ∧ 4 * C * η ε ≤ δacc ε / 2
  /-- SV-18.3/.14/.15 common failures with fixed budgets (XR-F10). -/
  κF : Type
  Fk : Finset κF
  badk : κF → ℝ → ℝ → Set Ω
  ζ : κF → ℝ
  hbadk : ∀ i ∈ Fk, ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → P.real (badk i ε R) ≤ ζ i
  hζ : ∑ i ∈ Fk, ζ i ≤ pUp / 8
  hgood : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ ω, ω ∉ ⋃ i ∈ Fk, badk i ε R →
    (∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) ∧
    (∀ x, cubicalRadius (x - 0) = R → S08GeodesicContact (D ω) R (AUp * s R ω) x →
      ∃ q ∈ W₁ (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
        (D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω)) ∧
    (∀ x, cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (D ω) R (AUp * s R ω) x →
      ∃ q ∈ W₂ (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
        (D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω))
  /-- SV-18.15 bins and grids. -/
  nc : ℕ
  J : ℕ
  θ₀ : ℝ
  hθ₀ : 0 ≤ θ₀
  grid : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → Finset Lab
  H : ℝ
  hH : 1 ≤ H
  hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
    ∀ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε,
      ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (d : ℝ))
  /-- SV-18.19 completed output events (13.26/A.2/A.9). -/
  A : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → Set (Distribution d)
  hA : ∀ ε R e b m Z, NullMeasurableSet (A ε R e b m Z) (P.map h)
  /-- SV-18.22 summed profiles. -/
  F : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space d, ℝ)
  M : ℝ
  hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M
  hinv : ∀ ε R e b m Z, ∀ᵐ ω ∂P, ∀ c : ℝ,
    addConst (addFun (h ω) (F ε R e b m Z)) c ∈ A ε R e b m Z ↔
      addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z
  /-- Counting constants. -/
  Gprof : Set ℤ
  σ : ℤ
  r : ℕ
  k : ℕ
  hk : 1 ≤ k
  θ : ℝ
  v₀ : ℝ
  α : ℝ
  κ : ℝ
  hθ : θ < 3 / 4
  hv₀ : 0 < v₀
  hv₀1 : v₀ ≤ 1
  hα0 : 0 < α
  hα1 : α < 1
  hκ : 0 ≤ κ
  hγ : 0 ≤ α * κ * θ₀ - 2 * (d : ℝ) * (1 - α)
  hdecay : 0 < (α * κ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1)
  hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m
  /-- SV-18.15–.18: on the near-maximal event outside the common failure, a menu
  pair, a bin, the heavy-bin labels `S0` with the unit bound, and a survivor scene
  whose output event is `A`. -/
  hsurvScene : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
    ∀ ω ∈ menuNearMaxEvent D E s C AUp (fun ε => W₁ (ε ^ (B₀ + 1)))
        (fun ε => W₂ (ε ^ (B₀ + 1))) pt₁ pt₂ δacc η ε R, ω ∉ ⋃ i ∈ Fk, badk i ε R →
      ∃ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
      ∃ S0 : Finset Lab, S0 ⊆ grid ε R e b ∧
        v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
        Nonempty (S18SurvivorSceneAVis (D ω) (E ω) (cappedConstraint (0 : Space d) R) S0 k r
          (assemblyQ b) (fun Z => h ω ∈ A ε R e b Z.card Z))
  /-- SV-18.20–.21 ledgers at the shifted fields. -/
  H₀ : ℝ
  Cl : ℝ
  c₁ : ℝ
  bl : ℝ
  Arest : ℝ
  hCc : c₁ < Cl
  hbl : 0 < bl
  /-- SV-18.20–.21: a.s., a ledger scene for every output family. -/
  hgeomScene : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
    ∀ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε,
    ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
      Nonempty (S18LedgerSceneSw (D ω) (E ω) (cappedConstraint (0 : Space d) R)
        (((grid ε R e b).powersetCard m).filter (fun Z =>
          addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z))
        (assemblyQ b) (ε ^ (B₀ + 1)) k m κ Cl c₁ bl Arest H₀)

attribute [instance] S18SceneDataSwAVisG.decLab

/-- The scene data (geodesic-contact access) and the trial-radius transport at `b₂` give PR-SV-18-B's
predecessor bundle at `b₂`. -/
theorem S18SceneDataSwAVisG.predecessors {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}
    (hh : IsNormalizedLGF h P) (hhm : Measurable h) {D E : Ω → ExtMetric (Space d)}
    {s : ℝ → Ω → ℝ} (hs : ∀ R ω, 0 ≤ s R ω) {C AUp pUp : ℝ} (hC : 0 < C) (hAUp : 0 < AUp)
    (X : S18SceneDataSwAVisG P h D E s C AUp pUp) {ARev pRev b₂ : ℝ}
    (htransport : ∀ j ∈ S18CappedGoodLevels P E D s ARev pRev b₂, j + X.σ ∈ X.Gprof) :
    S18SuppressionPredecessors (X.G₁ × X.G₂) (ℕ × Fin X.nc × Fin X.J × ℕ) (Finset X.Lab)
      P h D E s C AUp pUp ARev pRev b₂ := by
  classical
  refine s18_suppressionPredecessors_assembled_off_geo (H₀ := X.H₀) (Cl := X.Cl) (c₁ := X.c₁)
    (bl := X.bl) (Arest := X.Arest) hd P h hh hhm D E s hs hC hAUp X.W₁ X.W₂
    X.pt₁ X.pt₂ X.U₁ X.U₂ X.hU₁ X.hU₂ X.hCm X.hδ₀ X.hB₀ X.hW₁ X.hW₂ X.δacc X.η X.hη X.hεMax₀
    X.hδacc X.Fk X.badk X.ζ X.hbadk X.hζ X.hgood X.nc X.J X.hθ₀ X.grid X.hH X.hgrid X.A X.hA
    X.F X.hF X.hinv X.hk X.hθ X.hv₀ X.hv₀1 (cCount_pos X.k) X.hα0 X.hα1 X.hκ X.hγ X.hdecay
    X.hrk htransport ?_ X.hCc X.hbl ?_
  · intro ε hε R hR hdens ω hω hωU
    obtain ⟨e, he, b, hb, S0, hS0, hunit, ⟨sc⟩⟩ := X.hsurvScene ε hε R hR hdens ω hω hωU
    obtain ⟨I, out, hI, hout, hr, hA', hpos, hcard⟩ := sc.survivors
    exact ⟨e, he, b, hb, S0, I, out, hS0, hI, hout, hr, hA', hunit, hpos, hcard⟩
  · intro ε hε R hR hdens e he b hb m hm
    filter_upwards [X.hgeomScene ε hε R hR hdens e he b hb m hm] with ω hω
    obtain ⟨sc⟩ := hω
    exact sc.ledger

open Assembly Interfaces in
/-- IF-11's `I11SuppressionPredecessorsInput` from the geodesic-contact scene data of a canonical pair. -/
theorem i11_suppressionPredecessors_of_scenes_swaVisG (p : Parameters) (D E : Rule p)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {AUp pUp ARev pRev : ℝ}
    (hC : 0 < i11Upper p D E) (hAUp : 0 < AUp)
    (X : S18SceneDataSwAVisG (i11Law p) id (i11Metric D) (i11Metric E)
      (fun R h => i11RawUnit p c R 0 h) (i11Upper p D E) AUp pUp)
    (htransport : ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ →
      b₂ < i11Upper p E D →
      ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + X.σ ∈ X.Gprof) :
    I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev := by
  intro b₂ h1 h2 h3
  exact ⟨X.G₁ × X.G₂, ℕ × Fin X.nc × Fin X.J × ℕ, Finset X.Lab,
    X.predecessors (i11_two_le_dim p) (i11_isNormalizedLGF_id p) measurable_id
      (fun R h => mul_nonneg (hc R) (Real.exp_pos _).le) hC hAUp (htransport b₂ h1 h2 h3)⟩

end

section
open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

/-- The record's five failure events, with the access events at geodesic (two-sided) contacts (cost threshold
`AUp · s_R(0)`). -/
def s18RecBadG (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (C AUp B₀ : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (badL : ℝ → ℝ → Set (Distribution p.d))
    (Good : ℝ → ℝ → Set (Distribution p.d)) : Fin 5 → ℝ → ℝ → Set (Distribution p.d) :=
  ![fun _ _ => {ω | ¬ ∀ x y, i11Metric E ω (x, y) ≤ ENNReal.ofReal C * i11Metric D ω (x, y)},
    fun ε R => {ω | ¬ ∀ x, cubicalRadius (x - 0) = R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)},
    fun ε R => {ω | ¬ ∀ x, cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)},
    badL, fun ε R => (Good ε R)ᶜ]

/-- **The failure budgets of the record** (geodesic-contact access). -/
theorem s18RecBadG_le (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) {C AUp pUp B₀ δ₀ εMax₀ : ℝ}
    (hC : 0 < C) (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ))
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
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀)
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (Good : ℝ → ℝ → Set (Distribution p.d))
    (hGood : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂i11Law p, ω ∈ Good ε R) :
    ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      (i11Law p).real (s18RecBadG p D E c C AUp B₀ pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good i ε R) ≤
        s18RecZeta pUp i := by
  have h8C : 0 < 8 * C := by positivity
  intro i _ ε hε R hR
  have hδ : ε ^ (B₀ + 1) / (8 * C) ∈ Ioo 0 δ₀ :=
    ⟨div_pos (Real.rpow_pos_of_pos hε.1 _) h8C, hεsmall ε hε⟩
  have hη : s18RecEta B₀ C ε = ε ^ (B₀ + 1) / (8 * C) := max_eq_left hδ.1.le
  fin_cases i
  · have h0 : (i11Law p) {ω | ¬ ∀ x y, i11Metric E ω (x, y) ≤
        ENNReal.ofReal C * i11Metric D ω (x, y)} = 0 := ae_iff.mp hup.2
    show (i11Law p).real {ω | ¬ ∀ x y, i11Metric E ω (x, y) ≤
        ENNReal.ofReal C * i11Metric D ω (x, y)} ≤ 0
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  · show (i11Law p).real {ω | ¬ ∀ x, cubicalRadius (x - 0) = R →
        S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)} ≤ pUp / 24
    rw [hη]
    exact hacc₁ _ hδ R hR
  · show (i11Law p).real {ω | ¬ ∀ x, cubicalRadius (x - 0) = 2 * R →
        S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)} ≤ pUp / 24
    rw [hη]
    exact hacc₂ _ hδ R hR
  · show (i11Law p).real (badL ε R) ≤ pUp / 24
    exact hbadL ε hε R hR
  · have h0 : (i11Law p) (Good ε R)ᶜ = 0 := ae_iff.mp (hGood ε hε R hR)
    show (i11Law p).real (Good ε R)ᶜ ≤ 0
    rw [measureReal_def, h0, ENNReal.toReal_zero]

/-- **The record's good event** (geodesic-contact access). -/
theorem s18RecBadG_good (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) {C AUp B₀ : ℝ}
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (badL : ℝ → ℝ → Set (Distribution p.d))
    (Good : ℝ → ℝ → Set (Distribution p.d)) (ε R : ℝ) (ω : Distribution p.d)
    (hω : ω ∉ ⋃ i ∈ (Finset.univ : Finset (Fin 5)),
      s18RecBadG p D E c C AUp B₀ pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good i ε R) :
    (∀ x y, i11Metric E ω (x, y) ≤ ENNReal.ofReal C * i11Metric D ω (x, y)) ∧
    (∀ x, cubicalRadius (x - 0) = R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
      ∃ q ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
        (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
          ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)) ∧
    (∀ x, cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
      ∃ q ∈ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
        (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
          ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)) ∧
    ω ∉ badL ε R ∧ ω ∈ Good ε R := by
  have hn : ∀ i : Fin 5,
      ω ∉ s18RecBadG p D E c C AUp B₀ pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good i ε R :=
    fun i h => hω (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, h⟩)
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  have h4 := hn 4
  simp only [s18RecBadG, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons, mem_setOf_eq, not_not, mem_compl_iff] at h0 h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, h4⟩

end

section
open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **One complete `S18SceneDataSwAVisG` for canonical pairs** (geodesic-contact access). -/
theorem s18_sceneRecordAVisG_canonical (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) {C AUp pUp : ℝ} (hC : 0 < C) (hpUp : 0 < pUp)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C)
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
    -- the label system: its failure event, the survivor side's a.s. set, and its two clauses
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (Good : ℝ → ℝ → Set (Distribution p.d))
    (hGood : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂i11Law p, ω ∈ Good ε R)
    (hsurvL : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ Good ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ S0 : Finset Lab, S0 ⊆ grid ε R e b ∧
          v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
          Nonempty (S18SurvivorSceneAVis (i11Metric D ω) (i11Metric E ω)
            (cappedConstraint (0 : Space p.d) R) S0 k r (assemblyQ b)
            (fun Z => ω ∈ s18RecordEvent p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ ε R e b
              Z.card Z)))
    (hgeomL : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (I11LedgerInputs p D E (Sel R e)
        (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        (grid ε R e b)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀)) :
    ∃ X : S18SceneDataSwAVisG (i11Law p) id (i11Metric D) (i11Metric E)
      (fun R h => i11RawUnit p c R 0 h) C AUp pUp, X.Gprof = Gprof ∧ X.σ = σ := by
  obtain ⟨Sel, hSel, hSelm⟩ := exists_s18RecordSelector p hD.1 pt₁ pt₂
  have h8C : 0 < 8 * C := by positivity
  have hηε : ∀ ε ∈ Ioo 0 εMax₀, s18RecEta B₀ C ε = ε ^ (B₀ + 1) / (8 * C) := fun ε hε =>
    max_eq_left (div_pos (Real.rpow_pos_of_pos hε.1 _) h8C).le
  have hW : ∀ (Wm : ℝ → Finset (Fin p.d → ℚ)),
      (∀ δ ∈ Ioo 0 δ₀, ((Wm δ).card : ℝ) ≤ Cm * δ ^ (-K₀)) →
      ∀ δ ∈ Ioo 0 (8 * C * δ₀), ((s18RecW Wm C δ).card : ℝ) ≤ Cm * (8 * C) ^ K₀ * δ ^ (-K₀) := by
    intro Wm hWm δ hδ
    have hδ' : δ / (8 * C) ∈ Ioo 0 δ₀ :=
      ⟨div_pos hδ.1 h8C, by rw [div_lt_iff₀ h8C]; linarith [hδ.2]⟩
    have e : (δ / (8 * C)) ^ (-K₀) = (8 * C) ^ K₀ * δ ^ (-K₀) := by
      rw [Real.div_rpow hδ.1.le h8C.le, Real.rpow_neg h8C.le, div_inv_eq_mul, mul_comm]
    calc ((s18RecW Wm C δ).card : ℝ) ≤ Cm * (δ / (8 * C)) ^ (-K₀) := hWm _ hδ'
      _ = Cm * (8 * C) ^ K₀ * δ ^ (-K₀) := by rw [e]; ring
  have hδacc : ∀ ε ∈ Ioo 0 εMax₀, 0 < ε ^ (B₀ + 1) ∧ ε ^ (B₀ + 1) ≤ C * AUp ∧
      4 * C * s18RecEta B₀ C ε ≤ ε ^ (B₀ + 1) / 2 := by
    intro ε hε
    refine ⟨Real.rpow_pos_of_pos hε.1 _, (hεsmall ε hε).2, ?_⟩
    rw [hηε ε hε]
    apply le_of_eq
    field_simp
    ring
  exact ⟨{
    G₁ := Fin p.d → ℚ
    G₂ := Fin p.d → ℚ
    Lab := Lab
    W₁ := s18RecW Wm₁ C
    W₂ := s18RecW Wm₂ C
    pt₁ := pt₁
    pt₂ := pt₂
    U₁ := U₁
    U₂ := U₂
    hU₁ := hU₁
    hU₂ := hU₂
    Cm := Cm * (8 * C) ^ K₀
    K₀ := K₀
    δ₀ := 8 * C * δ₀
    B₀ := B₀
    hCm := mul_nonneg hCm (Real.rpow_nonneg h8C.le _)
    hδ₀ := mul_pos h8C hδ₀
    hB₀ := hB₀
    hW₁ := hW Wm₁ hWm₁
    hW₂ := hW Wm₂ hWm₂
    δacc := fun ε => ε ^ (B₀ + 1)
    η := s18RecEta B₀ C
    hη := fun ε => le_max_right _ _
    εMax₀ := εMax₀
    hεMax₀ := hεMax₀
    hδacc := hδacc
    κF := Fin 5
    Fk := Finset.univ
    badk := s18RecBadG p D E c C AUp B₀ pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good
    ζ := s18RecZeta pUp
    hbadk := s18RecBadG_le p c hC hup pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ hacc₁ hacc₂
      (fun ε hε => (hεsmall ε hε).1) badL hbadL Good hGood
    hζ := s18RecZeta_sum pUp
    hgood := fun ε _ R _ ω hω => by
      obtain ⟨h0, h1, h2, -, -⟩ := s18RecBadG_good p c pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good ε R ω hω
      exact ⟨h0, h1, h2⟩
    nc := nc
    J := J
    θ₀ := θ₀
    hθ₀ := hθ₀
    grid := grid
    H := H
    hH := hH
    hgrid := hgrid
    A := s18RecordEvent p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀
    hA := s18Record_hA p hD.1 hE.1 Sel hSelm pt₁ pt₂ f hf U hUo hUb F c θb bA c₁ κ C B₀
    F := F
    M := M
    hF := hF
    hinv := s18Record_hinv p hDpre hEpre Sel pt₁ pt₂ f U F c θb bA hθb c₁ κ C B₀
    Gprof := Gprof
    σ := σ
    r := r
    k := k
    hk := hk
    θ := θ
    v₀ := v₀
    α := α
    κ := κ
    hθ := hθ
    hv₀ := hv₀
    hv₀1 := hv₀1
    hα0 := hα0
    hα1 := hα1
    hκ := hκ
    hγ := hγ
    hdecay := hdecay
    hrk := hrk
    hsurvScene := fun ε hε R hR hdens ω hω hωU => by
      obtain ⟨-, -, -, h3, h4⟩ := s18RecBadG_good p c pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good ε R ω hωU
      exact hsurvL Sel hSel ε hε R hR hdens ω hω h3 h4
    H₀ := H₀
    Cl := C
    c₁ := c₁
    bl := bl
    Arest := Arest
    hCc := hCc
    hbl := hbl
    hgeomScene := fun ε hε R hR hdens e he b hb m hm =>
      s18Record_hgeom p hDpre c hC hup Sel pt₁ pt₂ hSel f U F θb bA hc₁ hCc hArest grid ε R hR e
        (hpt₁ R hR e.1) (hpt₂ R hR e.2) (hxy ε hε R hR e he) b m (Finset.mem_Icc.mp hm).2
        (hgeomL Sel hSel ε hε R hR hdens e he b hb m hm) }, rfl, rfl⟩

end

end PositiveQMetric

#print axioms PositiveQMetric.S18SceneDataSwAVisG
#print axioms PositiveQMetric.S18SceneDataSwAVisG.predecessors
#print axioms PositiveQMetric.i11_suppressionPredecessors_of_scenes_swaVisG
#print axioms PositiveQMetric.s18RecBadG_le
#print axioms PositiveQMetric.s18RecBadG_good
#print axioms PositiveQMetric.s18_sceneRecordAVisG_canonical
