import PositiveQMetric.S19.B2_Restoration
import PositiveQMetric.S19.Envelope

/-!
# Lemma 13.37 for the actual objects (SV-19.17–SV-19.19 composed)

Lemma 13.37, paper p. 88, text lines 4657–4682, and the hybrid-ledger paragraph after it
(lines 4683–4697). Blueprint `blueprint/SV-19.md`, steps SV-19.17, SV-19.18, SV-19.19, and
their use in SV-19.20.

Composition (no new input):

* Lemma 13.36 (`lemma13_36_full`, `B_16.lean`) fixes `p ∈ (0,1]` and `B ≥ 0` before the
  arm charge `ε`, and, for every `ε > 0`, gives the a.e.-measurable shell costs `H_{j,ε}`
  (`b2ShellCost`), their moment bound `E[H_{j,ε}^p] ≤ C_ε e^{Bj}` and the connectors (13.33)
  on one full-probability event;
* SV-19.17 (`Envelope.lean`): `ε` is chosen after `p, B` (`s19_exists_discount_charge`) so
  that `q = ε/(c+ε)` has `q^p e^B < 1`; then `H = Σ_j q^j H_{j,ε}` (`b2Discounted`) is
  a.e.-measurable, has a finite `p`-th moment and is finite a.s.;
* SV-19.18–SV-19.19 (`B2_Restoration.lean`): on that event, for every hybrid curve of
  `B_20.lean`, the restoration in the form `SV19_19RestorationInput` and the span cap;
* SV-19.20 (`B_20.lean`): `HybridCurve.hybrid_restoration_ledger` with its input
  discharged (`lemma13_37_hybrid_restoration`).

The named inputs are exactly those of `lemma13_36_full` (SV-19.13 geometry and mesh, U8,
U3, (13.1) and the deterministic-point moment, all in `B_Inputs.lean`), instantiated with
the cubical shells `b2Shell z R` and their crossing arms `b2ShellArm z R`.
`SV19_19RestorationInput` is no longer a hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric.S19

/-! ### The actual shell costs and the discounted envelope -/

/-- The shell cost `H_{j,ε}` of Lemma 13.36 exactly as built in `lemma13_36_full`
(SV-19.15's explicit budget: twice the sum over mesh vertices and edges of the local
units times the normalized intrinsic excess or edge cost, plus one unit of slack, divided by
the working unit `s = fieldUnit ξ Q h ρ z`), with arm coefficient `θ` (`θ = ε/(2C)`). -/
def b2ShellCost {d : ℕ} {Ω κ : Type*} [DecidableEq κ] (E : Ω → ExtMetric (Space d))
    (h : Ω → Distribution d) (ξ Q : ℝ) (z : Space d) (ρ : ℝ) (V : ℕ → Finset κ)
    (Ed : ℕ → Finset (Sym2 κ)) (u : ℕ → κ → Space d) (buf : ℕ → κ → Set (Space d))
    (AC : ℕ → κ → Set C(unitInterval, Space d)) (box : ℕ → Sym2 κ → Set (Space d))
    (δ : ℕ → κ ⊕ Sym2 κ → ℝ) (xc : ℕ → κ ⊕ Sym2 κ → Space d) (θ : ℝ) (j : ℕ) (ω : Ω) :
    ℝ≥0∞ :=
  shellBudget ((V j).disjSum (Ed j)) (fieldUnit ξ Q (h ω) ρ z)
    (fun i => fieldUnit ξ Q (h ω) (ρ * δ j i) (xc j i))
    (Sum.elim
      (fun v => anchoredExcess (E ω) (buf j v) (codeArm (AC j v)) (u j v) θ
        (fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v))) + 1)
      (fun e => edgeInternal (E ω) (box j) (u j) e /
        fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e)) + 1))

/-- The discounted restoration series `H = Σ_{j ≥ 0} q^j H_j` of Lemma 13.37 (the source's
`H`, distinct from the Gaussian field). -/
def b2Discounted {Ω : Type*} (q : ℝ) (H : ℕ → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (q ^ j) * H j ω

theorem b2Discounted_eq {Ω : Type*} {q : ℝ} (hq : 0 ≤ q) (H : ℕ → Ω → ℝ≥0∞) :
    b2Discounted q H = s19_discountedShellCost (ENNReal.ofReal q) H := by
  funext ω
  simp only [b2Discounted, s19_discountedShellCost, ENNReal.ofReal_pow hq]

/-- **SV-19.17 for a moment-controlled family.** If `E[H_j^p] ≤ K e^{Bj}` with `K < ∞`,
`0 < p ≤ 1` and `q^p e^B < 1`, then the discounted series is a.e.-measurable, has a finite
`p`-th moment and is finite almost surely. No independence of the shell costs is used. -/
theorem b2_discounted_envelope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Ω → ℝ≥0∞) (hH : ∀ j, AEMeasurable (H j) μ) {p q B : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (hq : 0 ≤ q) {K : ℝ≥0∞} (hK : K < ∞) (hsmall : q ^ p * Real.exp B < 1)
    (hmoment : ∀ j, (∫⁻ ω, (H j ω) ^ p ∂μ) ≤ K * ENNReal.ofReal (Real.exp (B * (j : ℝ)))) :
    AEMeasurable (b2Discounted q H) μ ∧ (∫⁻ ω, b2Discounted q H ω ^ p ∂μ) < ∞ ∧
      ∀ᵐ ω ∂μ, b2Discounted q H ω < ∞ := by
  have hs : (ENNReal.ofReal q) ^ p * ENNReal.ofReal (Real.exp B) < 1 := by
    rw [ENNReal.ofReal_rpow_of_nonneg hq hp.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hq p), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hsmall
  have hm (j : ℕ) : (∫⁻ ω, (H j ω) ^ p ∂μ) ≤ K * ENNReal.ofReal (Real.exp B) ^ j := by
    have he : ENNReal.ofReal (Real.exp (B * (j : ℝ))) = ENNReal.ofReal (Real.exp B) ^ j := by
      rw [mul_comm B, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos B).le]
    simpa only [he] using hmoment j
  rw [b2Discounted_eq hq]
  exact ⟨s19_discountedShellCost_aemeasurable μ _ H hH,
    (s19_discountedShellCost_moment μ H hH hp hp1 hK hs hm).2,
    s19_discountedShellCost_ae_lt_top μ H hH hp hp1 hK hs hm⟩

/-! ### Lemma 13.37 at one outcome -/

variable {d : ℕ}

/-- The first conclusion of Lemma 13.37 at one outcome, for every hybrid curve: whenever the
current hybrid curve (B_20) is fresh in the working region `work ⊇ {R_0 ≤ |x−z|_∞ < R_∞}`,
the discount support lies in the open initial cube `{|x−z|_∞ < R_0}`, both endpoints lie
outside the limiting cube `{|x−z|_∞ ≤ R_∞}` and the curve visits the open initial cube,
the SV-19.19 restoration holds (`SV19_19RestorationInput`, with `q = ε/(c+ε)`, `H` and `s`). -/
def B2RestorationAt (D E : ExtMetric (Space d)) (z : Space d) (R : ℕ → ℝ) (Rinf c ε : ℝ)
    (H s : ℝ≥0∞) : Prop :=
  ∀ (O : OriginalPath D) (hy : HybridCurve O E) (work support : Set (Space d)),
    hy.Fresh work → (∀ x, R 0 ≤ linfDist z x → linfDist z x < Rinf → x ∈ work) →
    (∀ x ∈ support, linfDist z x < R 0) →
    Rinf < linfDist z (hy.curve 0) → Rinf < linfDist z (hy.curve O.duration) →
    (∃ t ∈ Icc (0 : ℝ) O.duration, linfDist z (hy.curve t) < R 0) →
    SV19_19RestorationInput E hy.curve (hy.chronology c) O.duration c (ε / (c + ε)) H.toReal
      s.toReal work support

/-- The second conclusion of Lemma 13.37 (collector-span cap) at one outcome, for every
hybrid curve fresh in the working region with endpoints outside the limiting cube: if no
chronological interval with endpoints in `work` and mass `≥ b s`, `0 < b ≤ 1`, admits an
actual `E`-path in `work` of cost `< c` times its mass, the mass between any two visits of the
initial collector `{|x−z|_∞ ≤ R_0}` is at most `[1/(1−q) + H/(c+ε)] s`. -/
def B2SpanCapAt (D E : ExtMetric (Space d)) (z : Space d) (R : ℕ → ℝ) (Rinf c ε : ℝ)
    (H s : ℝ≥0∞) : Prop :=
  ∀ (O : OriginalPath D) (hy : HybridCurve O E) (work : Set (Space d)),
    hy.Fresh work → (∀ x, R 0 ≤ linfDist z x → linfDist z x < Rinf → x ∈ work) →
    Rinf < linfDist z (hy.curve 0) → Rinf < linfDist z (hy.curve O.duration) →
    ∀ b : ℝ, 0 < b → b ≤ 1 →
    (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ O.duration → hy.curve t₁ ∈ work →
      hy.curve t₂ ∈ work → ENNReal.ofReal (b * s.toReal) ≤ hy.chronology c (Icc t₁ t₂) →
      ∀ (γ : ℝ → Space d) (c₀ c₁ : ℝ), E.IsCurve γ c₀ c₁ → γ c₀ = hy.curve t₁ →
        γ c₁ = hy.curve t₂ → MapsTo γ (Icc c₀ c₁) work →
        ENNReal.ofReal c * hy.chronology c (Icc t₁ t₂) ≤ E.len γ c₀ c₁) →
    ∀ t₁ ∈ Icc (0 : ℝ) O.duration, ∀ t₂ ∈ Icc (0 : ℝ) O.duration,
      linfDist z (hy.curve t₁) ≤ R 0 → linfDist z (hy.curve t₂) ≤ R 0 →
      (hy.chronology c (Icc t₁ t₂)).toReal ≤
        (1 / (1 - ε / (c + ε)) + H.toReal / (c + ε)) * s.toReal

/-- **Lemma 13.37 at one outcome (SV-19.18–SV-19.19).** From the connector conclusion
(13.33) of Lemma 13.36 at this outcome, a finite discounted series and a positive finite
working unit, both conclusions of Lemma 13.37 hold for every hybrid curve. -/
theorem b2_lemma13_37_at {D E : ExtMetric (Space d)}
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => E p))
    (z : Space d) (R : ℕ → ℝ) (hR : StrictMono R) {Rinf : ℝ} (hRinf : ∀ j, R j < Rinf)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {s : ℝ≥0∞} (hs0 : 0 < s) (hstop : s < ∞)
    {H : ℕ → ℝ≥0∞} (hconn : B2ShellConnectors D E z R ε s H)
    (hsum : ∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j < ∞) :
    B2RestorationAt D E z R Rinf c ε (∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j) s ∧
      B2SpanCapAt D E z R Rinf c ε (∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j) s :=
  ⟨fun _ hy _ _ hf hwork hsupp h0 hT hvisit =>
      b2_restoration_input hElsc hy hf z R hR hRinf hwork hsupp h0 hT hvisit hc hε hs0 hstop
        hconn hsum,
    fun _ hy _ hf hwork h0 hT _ hb hb1 hno =>
      b2_collector_span_cap hy hf z R hR hRinf hwork h0 hT hc hε hstop hconn hsum hb hb1 hno⟩

/-! ### Lemma 13.37 for the actual canonical metric -/

/-- **Lemma 13.37 (SV-19.17–SV-19.19) for the actual objects.** Under exactly the inputs of
`lemma13_36_full` (SV-19.13 geometry for the cubical shells `b2Shell z R` and their crossing
arms `b2ShellArm z R`, mesh quantities and centres, U8, U3, (13.1), the deterministic-point
moment) and `0 < c`: there are `p ∈ (0,1]` and `B ≥ 0` (from Lemma 13.36, independent of `ε`)
and an arm charge `ε > 0`, chosen afterwards, with `q^p e^B < 1` for `q = ε/(c+ε)`, such that
the discounted series `H = Σ q^j H_{j,ε}` of the actual shell costs is a.e.-measurable, has a
finite `p`-th moment and is finite almost surely (SV-19.17), and on one full-probability event,
simultaneously for every original `D`-path and every hybrid curve, both conclusions of Lemma
13.37 hold with the working unit `s = fieldUnit ξ Q h ρ z` (SV-19.18–SV-19.19). -/
theorem lemma13_37_full {d : ℕ} (hd : 3 ≤ d) {Ω κ L : Type*}
    [MeasurableSpace Ω] [DecidableEq κ] [TopologicalSpace L] [PolishSpace L]
    [MeasurableSpace L] [BorelSpace L] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    (D E : Ω → ExtMetric (Space d)) {C : ℝ} (hU8 : U8ComparisonInput P D E C)
    (loc : Ω → L) (Rl : L → ExtMetric (Space d)) (hU3 : U3LocalReconstructionInput loc Rl E)
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (z : Space d) {ρ : ℝ} (hρ : 0 < ρ)
    (R : ℕ → ℝ) (hR : StrictMono R) {Rinf : ℝ} (hRinf : ∀ j, R j < Rinf)
    (V : ℕ → Finset κ) (u u' : ℕ → κ → Space d) (buf : ℕ → κ → Set (Space d))
    (AC : ℕ → κ → Set C(unitInterval, Space d)) (hAC : ∀ j, ∀ v ∈ V j, MeasurableSet (AC j v))
    (G : ℕ → SimpleGraph κ) (Ed : ℕ → Finset (Sym2 κ)) (box : ℕ → Sym2 κ → Set (Space d))
    (hgeom : SV19_13ShellGeometryInput (b2Shell z R) (b2ShellArm z R) V u u' buf
      (fun j v => codeArm (AC j v)) G Ed box)
    (δ : ℕ → κ ⊕ Sym2 κ → ℝ) (hδ : ∀ j i, 0 < δ j i) (xc : ℕ → κ ⊕ Sym2 κ → Space d)
    {lo hi count L' : ℝ}
    (hmesh : SV19_13MeshQuantitiesInput (fun j => (V j).disjSum (Ed j)) δ d lo hi count)
    (hcenters : SV19_13MeshCentersInput (fun j => (V j).disjSum (Ed j)) xc z ρ L')
    (Y : ℕ × κ → ℝ → Ω → ℝ≥0∞)
    (hcore : SV13_2CoreConnectionInput P E V buf (fun j v => codeArm (AC j v))
      (fun j v ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v))) Y)
    (hpt : SV13_3PointMomentInput P E V Ed buf u u' box
      (fun j v ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v)))
      (fun j e ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e))))
    {c : ℝ} (hc : 0 < c) :
    ∃ p B ε : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 ≤ B ∧ 0 < ε ∧ (ε / (c + ε)) ^ p * Real.exp B < 1 ∧
      let Hj := b2ShellCost E h ξ Q z ρ V Ed u buf AC box δ xc (ε / (2 * C))
      let Hs := b2Discounted (ε / (c + ε)) Hj
      (∀ j, AEMeasurable (Hj j) P) ∧
      (∃ Kε : ℝ≥0∞, Kε < ∞ ∧ ∀ j : ℕ,
        (∫⁻ ω, Hj j ω ^ p ∂P) ≤ Kε * ENNReal.ofReal (Real.exp (B * (j : ℝ)))) ∧
      AEMeasurable Hs P ∧ (∫⁻ ω, Hs ω ^ p ∂P) < ∞ ∧
      ∀ᵐ ω ∂P, Hs ω < ∞ ∧
        B2ShellConnectors (D ω) (E ω) z R ε (fieldUnit ξ Q (h ω) ρ z) (fun j => Hj j ω) ∧
        B2RestorationAt (D ω) (E ω) z R Rinf c ε (Hs ω) (fieldUnit ξ Q (h ω) ρ z) ∧
        B2SpanCapAt (D ω) (E ω) z R Rinf c ε (Hs ω) (fieldUnit ξ Q (h ω) ρ z) := by
  have hElsc : ∀ ω, LowerSemicontinuous (fun p : Space d × Space d => E ω p) := by
    obtain ⟨-, hRl, hE⟩ := hU3
    intro ω
    rw [hE ω]
    exact hRl.comp (continuous_const.prodMk continuous_id)
  obtain ⟨p, B, hp, hp1, hB, hmain⟩ := lemma13_36_full hd P hh D E hU8 loc Rl hU3 hξ hQ z hρ
    (b2Shell z R) (b2ShellArm z R) V u u' buf AC hAC G Ed box hgeom δ hδ xc hmesh hcenters Y
    hcore hpt
  obtain ⟨ε, hε, hq, -, hsmall⟩ := s19_exists_discount_charge (B := B) hc hp
  obtain ⟨hmeas, ⟨Kε, hKε, hmom⟩, hconn⟩ := hmain ε hε
  set Hj := b2ShellCost E h ξ Q z ρ V Ed u buf AC box δ xc (ε / (2 * C)) with hHj
  have hmeas' : ∀ j, AEMeasurable (Hj j) P := hmeas
  have hmom' : ∀ j : ℕ, (∫⁻ ω, Hj j ω ^ p ∂P) ≤
      Kε * ENNReal.ofReal (Real.exp (B * (j : ℝ))) := hmom
  obtain ⟨hHm, hHmom, hHfin⟩ :=
    b2_discounted_envelope P Hj hmeas' hp hp1 hq.le hKε hsmall hmom'
  refine ⟨p, B, ε, hp, hp1, hB, hε, hsmall, hmeas', ⟨Kε, hKε, hmom'⟩, hHm, hHmom, ?_⟩
  filter_upwards [hHfin, hconn] with ω hfin hω
  have hconnω : B2ShellConnectors (D ω) (E ω) z R ε (fieldUnit ξ Q (h ω) ρ z)
      (fun j => Hj j ω) := hω
  have hs0 : 0 < fieldUnit ξ Q (h ω) ρ z := fieldUnit_pos ξ Q (h ω) hρ z
  have hstop : fieldUnit ξ Q (h ω) ρ z < ∞ := ENNReal.ofReal_lt_top
  exact ⟨hfin, hconnω, b2_lemma13_37_at (hElsc ω) z R hR hRinf hc hε hs0 hstop hconnω hfin⟩

/-- **The hybrid restoration ledger of SV-19.20 with its SV-19.19 input discharged.** Under
the inputs of `lemma13_36_full` (for the cubical shells) and `0 < c < C` (`C` the U8
comparison constant), with `ε`, `q = ε/(c+ε)` and the discounted series `H` of
`lemma13_37_full`: on one full-probability event, for every original `D`-path, every hybrid
curve fresh in a working region `work ⊇ {R_0 ≤ |x−z|_∞ < R_∞}`, every discount support in the
open initial cube, with endpoints outside the limiting cube and a visit to the open initial
cube, there is an actual restoration on the current curve whose connector costs at most
`c t + e + A s` (`t`, `e` the swallowed original time and inserted cost, `A = 1 + (1−q)H`),
which raises the ledger by at most `−(C−c) t + A s ≤ A s`, removes every support visit, and
changes the curve only inside the contact interval. This is
`HybridCurve.hybrid_restoration_ledger` without its `SV19_19RestorationInput` hypothesis. -/
theorem lemma13_37_hybrid_restoration {d : ℕ} (hd : 3 ≤ d) {Ω κ L : Type*}
    [MeasurableSpace Ω] [DecidableEq κ] [TopologicalSpace L] [PolishSpace L]
    [MeasurableSpace L] [BorelSpace L] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    (D E : Ω → ExtMetric (Space d)) {C : ℝ} (hU8 : U8ComparisonInput P D E C)
    (loc : Ω → L) (Rl : L → ExtMetric (Space d)) (hU3 : U3LocalReconstructionInput loc Rl E)
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (z : Space d) {ρ : ℝ} (hρ : 0 < ρ)
    (R : ℕ → ℝ) (hR : StrictMono R) {Rinf : ℝ} (hRinf : ∀ j, R j < Rinf)
    (V : ℕ → Finset κ) (u u' : ℕ → κ → Space d) (buf : ℕ → κ → Set (Space d))
    (AC : ℕ → κ → Set C(unitInterval, Space d)) (hAC : ∀ j, ∀ v ∈ V j, MeasurableSet (AC j v))
    (G : ℕ → SimpleGraph κ) (Ed : ℕ → Finset (Sym2 κ)) (box : ℕ → Sym2 κ → Set (Space d))
    (hgeom : SV19_13ShellGeometryInput (b2Shell z R) (b2ShellArm z R) V u u' buf
      (fun j v => codeArm (AC j v)) G Ed box)
    (δ : ℕ → κ ⊕ Sym2 κ → ℝ) (hδ : ∀ j i, 0 < δ j i) (xc : ℕ → κ ⊕ Sym2 κ → Space d)
    {lo hi count L' : ℝ}
    (hmesh : SV19_13MeshQuantitiesInput (fun j => (V j).disjSum (Ed j)) δ d lo hi count)
    (hcenters : SV19_13MeshCentersInput (fun j => (V j).disjSum (Ed j)) xc z ρ L')
    (Y : ℕ × κ → ℝ → Ω → ℝ≥0∞)
    (hcore : SV13_2CoreConnectionInput P E V buf (fun j v => codeArm (AC j v))
      (fun j v ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v))) Y)
    (hpt : SV13_3PointMomentInput P E V Ed buf u u' box
      (fun j v ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v)))
      (fun j e ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e))))
    {c : ℝ} (hc : 0 < c) (hcC : c < C) :
    ∃ ε : ℝ, 0 < ε ∧
      let q := ε / (c + ε)
      let Hs := b2Discounted q (b2ShellCost E h ξ Q z ρ V Ed u buf AC box δ xc (ε / (2 * C)))
      (∀ᵐ ω ∂P, Hs ω < ∞) ∧
      ∀ᵐ ω ∂P, ∀ (O : OriginalPath (D ω)) (hy : HybridCurve O (E ω))
        (work support : Set (Space d)) (hf : hy.Fresh work),
        (∀ x, R 0 ≤ linfDist z x → linfDist z x < Rinf → x ∈ work) →
        (∀ x ∈ support, linfDist z x < R 0) →
        Rinf < linfDist z (hy.curve 0) → Rinf < linfDist z (hy.curve O.duration) →
        (∃ t ∈ Icc (0 : ℝ) O.duration, linfDist z (hy.curve t) < R 0) →
        ∃ r : HybridCurve.Restoration hy work support,
          ((E ω).len r.connector r.left r.right).toReal ≤
            c * r.swallowedTime + r.swallowedCost +
              (1 + (1 - q) * (Hs ω).toReal) * (fieldUnit ξ Q (h ω) ρ z).toReal ∧
          (r.apply hf).ledger C ≤ hy.ledger C - (C - c) * r.swallowedTime +
            (1 + (1 - q) * (Hs ω).toReal) * (fieldUnit ξ Q (h ω) ρ z).toReal ∧
          (r.apply hf).ledger C ≤ hy.ledger C +
            (1 + (1 - q) * (Hs ω).toReal) * (fieldUnit ξ Q (h ω) ρ z).toReal ∧
          (∀ t ∈ Icc (0 : ℝ) O.duration, (r.apply hf).curve t ∉ support) ∧
          EqOn (r.apply hf).curve hy.curve (Ioo r.left r.right)ᶜ := by
  obtain ⟨p, B, ε, hp, hp1, hB, hε, hsmall, -, -, -, -, hae⟩ :=
    lemma13_37_full hd P hh D E hU8 loc Rl hU3 hξ hQ z hρ R hR hRinf V u u' buf AC hAC G Ed box
      hgeom δ hδ xc hmesh hcenters Y hcore hpt hc
  have hd' : 0 < c + ε := by linarith
  have hq1 : ε / (c + ε) < 1 := (div_lt_one hd').mpr (by linarith)
  refine ⟨ε, hε, ?_, ?_⟩
  · filter_upwards [hae] with ω hω
    exact hω.1
  · filter_upwards [hae] with ω hω
    intro O hy work support hf hwork hsupp h0 hT hvisit
    have hs : 0 < (fieldUnit ξ Q (h ω) ρ z).toReal :=
      ENNReal.toReal_pos (fieldUnit_pos ξ Q (h ω) hρ z).ne' ENNReal.ofReal_ne_top
    exact hy.hybrid_restoration_ledger hf hc hcC hq1 ENNReal.toReal_nonneg hs
      (hω.2.2.1 O hy work support hf hwork hsupp h0 hT hvisit)

end PositiveQMetric.S19

#print axioms PositiveQMetric.S19.b2_discounted_envelope
#print axioms PositiveQMetric.S19.b2_lemma13_37_at
#print axioms PositiveQMetric.S19.lemma13_37_full
#print axioms PositiveQMetric.S19.lemma13_37_hybrid_restoration
